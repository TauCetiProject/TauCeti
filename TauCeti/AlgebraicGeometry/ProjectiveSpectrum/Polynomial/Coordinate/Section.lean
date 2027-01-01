/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Tautological coordinates on polynomial projective space

Each variable gives a section of `𝒪(1)`. Its nonvanishing locus is the corresponding
standard open. On the chart where one coordinate generates `𝒪(1)`, the other
coordinates are its multiples by the corresponding ratios. Since the coordinates generate `𝒪(1)`,
a morphism out of its pullback along any `g : X ⟶ Proj 𝒜` is determined by its values on the
pulled-back coordinates (`Scheme.Hom.pullbackPolynomialTwistingSheaf_hom_ext`).

The isomorphism `Proj (Sym M) ≅ Proj R[Xᵢ]` given by a basis of `M` is compatible with the twisting
sheaves (`Module.Basis.pullback_projSymmetricAlgebraIsoPolynomial_hom_twistingSheaf`), so results
about `𝒪(n)` on `Proj (Sym M)` transport to polynomial projective space.

Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/TwistingSheaf.lean`.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Proj

universe u

variable {R I : Type u} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒯" => twistingSheaf 𝒜 1
local notation "D[" i "]" => basicOpen 𝒜 (MvPolynomial.X i)

/-- The twisting sheaves on polynomial projective space are invertible. -/
instance isInvertible_twistingSheaf_polynomial (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) (twistingSheaf 𝒜 n) :=
  isInvertible_twistingSheaf_of_iSup_eq_top MvPolynomial.X
    MvPolynomial.X_mem_homogeneousSubmodule (iSup_basicOpen_X_eq_top R I) n

/-- The section of `𝒪(1)` associated to the homogeneous variable `Xᵢ`, restricted to an
arbitrary open `U`. -/
noncomputable def polynomialCoordinateSection (U : (Proj 𝒜).Opens) (i : I) : Γ(𝒯, U) :=
  toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl U
    ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩

/-- The coordinate section of `𝒪(1)` is the image of its homogeneous variable. -/
theorem polynomialCoordinateSection_def (U : (Proj 𝒜).Opens) (i : I) :
    polynomialCoordinateSection U i =
      toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl U
        ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩ :=
  (rfl)

/-- Restriction sends the coordinate section to the same coordinate on the smaller open. -/
@[simp]
theorem res_polynomialCoordinateSection {U V : (Proj 𝒜).Opens} (j : V ⟶ U) (i : I) :
    (𝒯).presheaf.map j.op (polynomialCoordinateSection U i) = polynomialCoordinateSection V i :=
  res_toTwistingSheaf rfl j _

/-- A homogeneous coordinate generates `𝒪(1)` on an open precisely where that open meets the
standard open of its variable. -/
@[simp]
theorem nonvanishingLocus_polynomialCoordinateSection (U : (Proj 𝒜).Opens) (i : I) :
    (𝒯).nonvanishingLocus (polynomialCoordinateSection U i) = U ⊓ D[i] := by
  rw [← res_polynomialCoordinateSection (homOfLE le_top) i,
    Scheme.Modules.nonvanishingLocus_map]
  congr 1
  exact twistingSheaf.nonvanishingLocus_toTwistingSheaf MvPolynomial.X
    MvPolynomial.X_mem_homogeneousSubmodule (iSup_basicOpen_X_eq_top R I) 1
    ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩

/-- The coordinate sections of `𝒪(1)` have no common zero. -/
theorem iSup_nonvanishingLocus_polynomialCoordinateSection_eq_top :
    ⨆ i : I, (𝒯).nonvanishingLocus (polynomialCoordinateSection ⊤ i) = ⊤ := by
  simp only [nonvanishingLocus_polynomialCoordinateSection, top_inf_eq]
  exact iSup_basicOpen_X_eq_top R I

/-- The ratio `Xⱼ / Xᵢ` times the denominator coordinate is the numerator coordinate
on the standard open of the denominator. -/
@[simp]
theorem awayXRatio_smul_polynomialCoordinateSection (i j : I) :
    awayToSection 𝒜 (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j) •
        polynomialCoordinateSection D[i] i = polynomialCoordinateSection D[i] j := by
  rw [polynomialCoordinateSection_def D[i] i, polynomialCoordinateSection_def D[i] j,
    TauCeti.MvPolynomial.awayXRatio_def]
  exact twistingSheaf.awayMk_smul_toTwistingSheaf_one
    ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩
    ⟨MvPolynomial.X j, MvPolynomial.X_mem_homogeneousSubmodule j⟩

end AlgebraicGeometry.Proj

namespace Module.Basis

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {R M ι : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **The basis isomorphism is compatible with twisting sheaves.** For a basis `b` of `M` indexed by
`ι`, the isomorphism `Proj (Sym_R M) ≅ Proj R[Xᵢ]` pulls the class of `𝒪(n)` on polynomial
projective space back to the class of `𝒪(n)` on `Proj (Sym_R M)`. -/
theorem pullback_projSymmetricAlgebraIsoPolynomial_hom_twistingSheaf (b : Basis ι R M) (n : ℤ) :
    LineBundleClass.pullback b.projSymmetricAlgebraIsoPolynomial.hom
        (LineBundleClass.mk
          ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι R) n, inferInstance⟩) =
      LineBundleClass.mk
        ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) n,
          inferInstance⟩ := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  refine ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫ ?_⟩
  rw [projSymmetricAlgebraIsoPolynomial_hom]
  exact Proj.pullbackTwistingSheafIso _ _ MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule
    (Proj.iSup_basicOpen_X_eq_top R ι) n

end Module.Basis

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X : Scheme.{u}} {R I : Type u} [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒯" => Proj.twistingSheaf 𝒜 1
local notation "coord" => Proj.polynomialCoordinateSection (R := R) (I := I)

/-- Pullback of the coordinate sections generates the pulled-back twisting sheaf, so a morphism
out of it is determined by its values on those sections. -/
theorem pullbackPolynomialTwistingSheaf_hom_ext (g : X ⟶ Proj 𝒜) {N : X.Modules}
    (p q : (Scheme.Modules.pullback g).obj 𝒯 ⟶ N)
    (h : ∀ i, p.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i)) =
      q.app ⊤ (g.pullbackSectionsLE 𝒯 ⊤ ⊤ g.preimage_top.ge (coord ⊤ i))) :
    p = q := by
  refine TauCeti.AlgebraicGeometry.hom_ext_of_iSup_nonvanishingLocus_eq_top ?_ _ _ h
  simp only [g.nonvanishingLocus_pullbackSectionsLE,
    Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq]
  exact g.iSup_preimage_eq_top (Proj.iSup_basicOpen_X_eq_top R I)

end AlgebraicGeometry.Scheme.Hom
