/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Rename
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Polynomial projective spectra

The projective spectrum of a polynomial ring with finitely many degree-one variables is
projective over its coefficient ring. Over a domain it is integral as soon as there is a variable.
A basis `b` of an `R`-module `M`, indexed by `ι`, identifies the projective spectrum
`Proj (Sym_R M)` of the module of homogeneous coordinates `M` with the polynomial projective space
`Proj R[Xᵢ | i ∈ ι]` over `Spec R` (`Module.Basis.projSymmetricAlgebraIsoPolynomial`), sending the
generator of `b i` to `Xᵢ`. For the standard basis of `σ →₀ R` this gives the closed immersion
into the ambient scheme used by `Scheme.IsProjectiveOver`.
Renaming the variables along a bijection `σ ≃ τ` identifies `Proj R[σ]` with `Proj R[τ]` over
`Spec R` (`Proj.polynomialIsoOfEquiv`).

For a singleton variable type the unique standard chart is the whole scheme, and its
coefficient morphism is an isomorphism. This supplies the empty finite product of projective
schemes over an affine base.

A graded substitution of polynomial rings induces a map of projective spectra lying over the
coefficient homomorphism given by its degree-zero part.

The general chart extensionality argument is in `ProjectiveSpectrum.ChartEquality`.
-/

public section

open CategoryTheory HomogeneousLocalization TopologicalSpace
open MvPolynomial TauCeti.MvPolynomial

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

/-- The standard coordinate opens cover polynomial projective space. -/
theorem iSup_basicOpen_X_eq_top (R : Type u) (σ : Type v) [CommRing R] :
    ⨆ i : σ, basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) = ⊤ :=
  iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule σ R) MvPolynomial.X
    (MvPolynomial.irrelevant_eq_span_X σ R).le

variable (R σ : Type u) [CommRing R]

/-- Polynomial projective space over a domain, with at least one coordinate, is integral. -/
instance isIntegral_polynomial [IsDomain R] [Nonempty σ] :
    IsIntegral (Proj (MvPolynomial.homogeneousSubmodule σ R)) := by
  obtain ⟨j⟩ := ‹Nonempty σ›
  refine isIntegral_of_isDomain _ fun h ↦ MvPolynomial.X_ne_zero (R := R) j ?_
  have := HomogeneousIdeal.mem_irrelevant_of_mem (MvPolynomial.homogeneousSubmodule σ R) one_pos
    (MvPolynomial.X_mem_homogeneousSubmodule (R := R) j)
  rwa [h, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this

section Singleton

variable [Unique σ]

/-- The standard open for the only variable is the entire polynomial projective spectrum. -/
theorem basicOpen_X_eq_top :
    basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X default) = ⊤ := by
  have h := iSup_basicOpen_X_eq_top R σ
  rwa [iSup_unique] at h

/-- Polynomial projective space on one homogeneous coordinate is its affine base. -/
instance isIso_toSpecCoeff_unique :
    IsIso (toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R)) := by
  have : IsIso (awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X default)
      (MvPolynomial.X_mem_homogeneousSubmodule default) one_pos) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _
      ((opensRange_awayι _ _ _ one_pos).trans (basicOpen_X_eq_top R σ))
  have : IsIso (CommRingCat.ofHom (algebraMap R
      (Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X (default : σ))))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (TauCeti.MvPolynomial.bijective_algebraMap_awayX R σ)
  have : IsIso (awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X default)
      (MvPolynomial.X_mem_homogeneousSubmodule default) one_pos ≫
      toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R)) := by
    rw [awayι_toSpecCoeff]
    infer_instance
  exact IsIso.of_isIso_comp_left (awayι (MvPolynomial.homogeneousSubmodule σ R)
    (MvPolynomial.X default) (MvPolynomial.X_mem_homogeneousSubmodule default) one_pos) _

end Singleton

/-- A polynomial projective spectrum lies over its coefficient ring. -/
noncomputable instance polynomialOver :
    (Proj (MvPolynomial.homogeneousSubmodule σ R)).Over (Spec (.of R)) :=
  ⟨toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R)⟩

/-- The structure map of a polynomial projective spectrum is its coefficient morphism. -/
@[simp]
theorem over_polynomial :
    Proj (MvPolynomial.homogeneousSubmodule σ R) ↘ Spec (.of R) =
      toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R) := rfl

end AlgebraicGeometry.Proj

namespace Module.Basis

open AlgebraicGeometry TauCeti.SymmetricAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {R M ι : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The isomorphism between the projective spectrum `Proj (Sym_R M)` of the module of homogeneous
coordinates `M` and the polynomial projective space `Proj R[Xᵢ]` induced by a basis `b` of `M`
indexed by `ι`. It identifies the coordinate `b i` with the variable `Xᵢ`. -/
noncomputable def projSymmetricAlgebraIsoPolynomial (b : Basis ι R M) :
    Proj (homogeneousSubmodule R M) ≅ Proj (MvPolynomial.homogeneousSubmodule ι R) :=
  Proj.mapIso (SymmetricAlgebra.equivMvPolynomialSymmGraded b)
    (SymmetricAlgebra.equivMvPolynomialGraded b) (fun a ↦ by simp) (fun p ↦ by simp)

/-- The basis isomorphism is the map of projective spectra induced by the graded inverse of the
polynomial equivalence. -/
theorem projSymmetricAlgebraIsoPolynomial_hom (b : Basis ι R M) :
    b.projSymmetricAlgebraIsoPolynomial.hom =
      Proj.map (SymmetricAlgebra.equivMvPolynomialSymmGraded b)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          fun a ↦ ⟨SymmetricAlgebra.equivMvPolynomial b a, by simp⟩) := by
  rw [projSymmetricAlgebraIsoPolynomial, Proj.mapIso_hom]

/-- The inverse of the basis isomorphism is the map of projective spectra induced by the graded
polynomial equivalence. -/
theorem projSymmetricAlgebraIsoPolynomial_inv (b : Basis ι R M) :
    b.projSymmetricAlgebraIsoPolynomial.inv =
      Proj.map (SymmetricAlgebra.equivMvPolynomialGraded b)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          fun p ↦ ⟨(SymmetricAlgebra.equivMvPolynomial b).symm p, by simp⟩) := by
  rw [projSymmetricAlgebraIsoPolynomial, Proj.mapIso_inv]

/-- A polynomial lies in the homogeneous prime of the image of a point of `Proj (Sym_R M)` exactly
when the corresponding element of the symmetric algebra lies in the prime of that point. -/
@[simp]
theorem mem_projSymmetricAlgebraIsoPolynomial_hom_asHomogeneousIdeal (b : Basis ι R M)
    (x : ProjectiveSpectrum (homogeneousSubmodule R M)) (p : MvPolynomial ι R) :
    p ∈ (b.projSymmetricAlgebraIsoPolynomial.hom x :
        ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι R)).asHomogeneousIdeal ↔
      (SymmetricAlgebra.equivMvPolynomial b).symm p ∈ x.asHomogeneousIdeal := by
  rw [projSymmetricAlgebraIsoPolynomial_hom, Proj.map_asHomogeneousIdeal,
    ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_comap, Ideal.mem_comap]
  simp [HomogeneousIdeal.mem_iff]

/-- An element of the symmetric algebra lies in the homogeneous prime of the image of a point of
`Proj R[Xᵢ]` exactly when the corresponding polynomial lies in the prime of that point. -/
@[simp]
theorem mem_projSymmetricAlgebraIsoPolynomial_inv_asHomogeneousIdeal (b : Basis ι R M)
    (y : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι R)) (a : SymmetricAlgebra R M) :
    a ∈ (b.projSymmetricAlgebraIsoPolynomial.inv y :
        ProjectiveSpectrum (homogeneousSubmodule R M)).asHomogeneousIdeal ↔
      SymmetricAlgebra.equivMvPolynomial b a ∈ y.asHomogeneousIdeal := by
  rw [projSymmetricAlgebraIsoPolynomial_inv, Proj.map_asHomogeneousIdeal,
    ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_comap, Ideal.mem_comap]
  simp [HomogeneousIdeal.mem_iff]

/-- The polynomial standard open of a variable pulls back along the basis isomorphism to the
coordinate open of the corresponding basis vector. -/
@[simp]
theorem projSymmetricAlgebraIsoPolynomial_hom_preimage_basicOpen (b : Basis ι R M) (i : ι) :
    b.projSymmetricAlgebraIsoPolynomial.hom ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i) =
      Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)) := by
  rw [projSymmetricAlgebraIsoPolynomial_hom, Proj.map_preimage_basicOpen,
    SymmetricAlgebra.equivMvPolynomialSymmGraded_apply, SymmetricAlgebra.equivMvPolynomial_symm_X]

/-- The coordinate open of a basis vector pulls back, along the inverse of the basis isomorphism,
to the polynomial standard open of the corresponding variable. -/
@[simp]
theorem projSymmetricAlgebraIsoPolynomial_inv_preimage_basicOpen (b : Basis ι R M) (i : ι) :
    b.projSymmetricAlgebraIsoPolynomial.inv ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)) =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i) := by
  rw [projSymmetricAlgebraIsoPolynomial_inv, Proj.map_preimage_basicOpen,
    SymmetricAlgebra.equivMvPolynomialGraded_apply, SymmetricAlgebra.equivMvPolynomial_ι_apply]

/-- The isomorphism induced by a basis lies over `Spec R`: it carries the coefficient morphism of
the polynomial projective space to that of `Proj (Sym_R M)`. -/
@[reassoc (attr := simp)]
theorem projSymmetricAlgebraIsoPolynomial_hom_toSpecCoeff (b : Basis ι R M) :
    b.projSymmetricAlgebraIsoPolynomial.hom ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι R) =
      projToSpec R M := by
  rw [projToSpec_def, ← Proj.toSpecCoeff_def, projSymmetricAlgebraIsoPolynomial_hom]
  exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (by
    simpa [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap] using
      (SymmetricAlgebra.equivMvPolynomial b).symm.commutes r)

/-- The inverse of the isomorphism induced by a basis lies over `Spec R`: it carries the
coefficient morphism of `Proj (Sym_R M)` to that of the polynomial projective space. -/
@[reassoc (attr := simp)]
theorem projSymmetricAlgebraIsoPolynomial_inv_projToSpec (b : Basis ι R M) :
    b.projSymmetricAlgebraIsoPolynomial.inv ≫ projToSpec R M =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι R) := by
  rw [Iso.inv_comp_eq, projSymmetricAlgebraIsoPolynomial_hom_toSpecCoeff]

/-- The isomorphism induced by a basis is a morphism of schemes over `Spec R`. -/
instance isOver_projSymmetricAlgebraIsoPolynomial_hom (b : Basis ι R M) :
    b.projSymmetricAlgebraIsoPolynomial.hom.IsOver (Spec (.of R)) :=
  ⟨projSymmetricAlgebraIsoPolynomial_hom_toSpecCoeff b⟩

/-- The inverse of the isomorphism induced by a basis is a morphism of schemes over `Spec R`. -/
instance isOver_projSymmetricAlgebraIsoPolynomial_inv (b : Basis ι R M) :
    b.projSymmetricAlgebraIsoPolynomial.inv.IsOver (Spec (.of R)) :=
  ⟨projSymmetricAlgebraIsoPolynomial_inv_projToSpec b⟩

end Module.Basis

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable (R σ : Type u) [CommRing R]

section Map

variable {R σ} {S τ : Type u} [CommRing S]

/-- A graded substitution of polynomial rings lies over the coefficient homomorphism given by
its degree-zero part. -/
@[reassoc]
theorem map_toSpecCoeff_polynomial
    (F : MvPolynomial.homogeneousSubmodule τ S →+*ᵍ MvPolynomial.homogeneousSubmodule σ R)
    (hF : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule σ R) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule τ S)).map F) :
    map F hF ≫ toSpecCoeff (MvPolynomial.homogeneousSubmodule τ S) =
      toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R) ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.constantCoeff.comp (F.toRingHom.comp MvPolynomial.C))) := by
  rw [toSpecCoeff_def, map_toSpecZero_assoc, toSpecCoeff_def, Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 3
  refine RingHom.ext fun x ↦ Subtype.ext ?_
  have hmem : F (MvPolynomial.C x) ∈ MvPolynomial.homogeneousSubmodule σ R 0 :=
    F.map_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_C _ x))
  simpa only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
    MvPolynomial.algebraMap_eq, RingHom.comp_apply, GradedRingHom.coe_toRingHom] using
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hmem).eq_C_constantCoeff

end Map

section Reindex

variable {σ} {τ υ : Type u}

/-- The isomorphism `Proj R[σ] ≅ Proj R[τ]` of polynomial projective spaces induced by a bijection
`e : σ ≃ τ` of the coordinates: the map of projective spectra induced by the graded renamings of
the variables along `e.symm` and `e` (`polynomialIsoOfEquiv_hom`, `polynomialIsoOfEquiv_inv`). -/
noncomputable def polynomialIsoOfEquiv (e : σ ≃ τ) :
    Proj (MvPolynomial.homogeneousSubmodule σ R) ≅ Proj (MvPolynomial.homogeneousSubmodule τ R) :=
  mapIso (MvPolynomial.renameGraded R e.symm) (MvPolynomial.renameGraded R e)
    (fun p ↦ by simp [MvPolynomial.rename_rename]) (fun p ↦ by simp [MvPolynomial.rename_rename])

/-- The isomorphism induced by a bijection `e` of the coordinates is the map of projective spectra
induced by renaming the variables along `e.symm`. -/
theorem polynomialIsoOfEquiv_hom (e : σ ≃ τ) :
    (polynomialIsoOfEquiv R e).hom =
      map (MvPolynomial.renameGraded R e.symm)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          fun p ↦ ⟨MvPolynomial.rename e p, by simp [MvPolynomial.rename_rename]⟩) := by
  rw [polynomialIsoOfEquiv, mapIso_hom]

/-- The inverse of the isomorphism induced by a bijection `e` of the coordinates is the map of
projective spectra induced by renaming the variables along `e`. -/
theorem polynomialIsoOfEquiv_inv (e : σ ≃ τ) :
    (polynomialIsoOfEquiv R e).inv =
      map (MvPolynomial.renameGraded R e)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          fun p ↦ ⟨MvPolynomial.rename e.symm p, by simp [MvPolynomial.rename_rename]⟩) := by
  rw [polynomialIsoOfEquiv, mapIso_inv]

/-- Renaming the coordinates along the identity is the identity. -/
@[simp]
theorem polynomialIsoOfEquiv_refl : polynomialIsoOfEquiv R (Equiv.refl σ) = Iso.refl _ := by
  ext1
  rw [polynomialIsoOfEquiv_hom, Iso.refl_hom, ← map_id]
  congr 1
  exact GradedRingHom.ext fun p ↦ by simp

/-- The inverse of the renaming of the coordinates along `e` is the renaming along `e.symm`. -/
@[simp]
theorem polynomialIsoOfEquiv_symm (e : σ ≃ τ) :
    (polynomialIsoOfEquiv R e).symm = polynomialIsoOfEquiv R e.symm := by
  ext1
  rw [Iso.symm_hom, polynomialIsoOfEquiv_inv, polynomialIsoOfEquiv_hom]
  simp only [Equiv.symm_symm]

/-- Renaming the coordinates along `e` and then along `f` is renaming along `e.trans f`. -/
theorem polynomialIsoOfEquiv_trans (e : σ ≃ τ) (f : τ ≃ υ) :
    polynomialIsoOfEquiv R (e.trans f) = polynomialIsoOfEquiv R e ≪≫ polynomialIsoOfEquiv R f := by
  ext1
  rw [Iso.trans_hom, polynomialIsoOfEquiv_hom, polynomialIsoOfEquiv_hom, polynomialIsoOfEquiv_hom,
    ← map_comp]
  congr 1
  rw [MvPolynomial.renameGraded_comp_renameGraded]
  rfl

/-- The isomorphism induced by a bijection of the coordinates lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem polynomialIsoOfEquiv_hom_toSpecCoeff (e : σ ≃ τ) :
    (polynomialIsoOfEquiv R e).hom ≫ toSpecCoeff (MvPolynomial.homogeneousSubmodule τ R) =
      toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R) := by
  have h : MvPolynomial.constantCoeff.comp
      ((MvPolynomial.renameGraded R e.symm).toRingHom.comp MvPolynomial.C) = RingHom.id R :=
    RingHom.ext fun x ↦ by simp
  rw [polynomialIsoOfEquiv_hom, map_toSpecCoeff_polynomial, h, CommRingCat.ofHom_id, Spec.map_id,
    Category.comp_id]

/-- The inverse of the isomorphism induced by a bijection of the coordinates lies over
`Spec R`. -/
@[reassoc (attr := simp)]
theorem polynomialIsoOfEquiv_inv_toSpecCoeff (e : σ ≃ τ) :
    (polynomialIsoOfEquiv R e).inv ≫ toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R) =
      toSpecCoeff (MvPolynomial.homogeneousSubmodule τ R) := by
  rw [Iso.inv_comp_eq, polynomialIsoOfEquiv_hom_toSpecCoeff]

/-- The isomorphism induced by a bijection of the coordinates is a morphism of schemes over
`Spec R`. -/
instance isOver_polynomialIsoOfEquiv_hom (e : σ ≃ τ) :
    (polynomialIsoOfEquiv R e).hom.IsOver (Spec (.of R)) :=
  ⟨polynomialIsoOfEquiv_hom_toSpecCoeff R e⟩

/-- The inverse of the isomorphism induced by a bijection of the coordinates is a morphism of
schemes over `Spec R`. -/
instance isOver_polynomialIsoOfEquiv_inv (e : σ ≃ τ) :
    (polynomialIsoOfEquiv R e).inv.IsOver (Spec (.of R)) :=
  ⟨polynomialIsoOfEquiv_inv_toSpecCoeff R e⟩

/-- A polynomial lies in the homogeneous prime of the image of a point of `Proj R[σ]` under the
renaming of the coordinates along `e` exactly when its renaming along `e.symm` lies in the prime of
that point. -/
@[simp]
theorem mem_polynomialIsoOfEquiv_hom_asHomogeneousIdeal (e : σ ≃ τ)
    (x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule σ R)) (p : MvPolynomial τ R) :
    p ∈ ((polynomialIsoOfEquiv R e).hom x :
        ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule τ R)).asHomogeneousIdeal ↔
      MvPolynomial.rename e.symm p ∈ x.asHomogeneousIdeal := by
  rw [polynomialIsoOfEquiv_hom, map_asHomogeneousIdeal, ← HomogeneousIdeal.mem_iff,
    HomogeneousIdeal.toIdeal_comap, Ideal.mem_comap]
  simp [HomogeneousIdeal.mem_iff]

/-- A polynomial lies in the homogeneous prime of the image of a point of `Proj R[τ]` under the
inverse renaming of the coordinates along `e` exactly when its renaming along `e` lies in the
prime of that point. -/
@[simp]
theorem mem_polynomialIsoOfEquiv_inv_asHomogeneousIdeal (e : σ ≃ τ)
    (y : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule τ R)) (p : MvPolynomial σ R) :
    p ∈ ((polynomialIsoOfEquiv R e).inv y :
        ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule σ R)).asHomogeneousIdeal ↔
      MvPolynomial.rename e p ∈ y.asHomogeneousIdeal := by
  rw [polynomialIsoOfEquiv_inv, map_asHomogeneousIdeal, ← HomogeneousIdeal.mem_iff,
    HomogeneousIdeal.toIdeal_comap, Ideal.mem_comap]
  simp [HomogeneousIdeal.mem_iff]

/-- The standard open of the variable `X (e i)` pulls back, along the renaming of the coordinates
along `e`, to the standard open of `X i`. -/
@[simp]
theorem polynomialIsoOfEquiv_hom_preimage_basicOpen (e : σ ≃ τ) (i : σ) :
    (polynomialIsoOfEquiv R e).hom ⁻¹ᵁ
        basicOpen (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X (e i)) =
      basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) := by
  rw [polynomialIsoOfEquiv_hom, map_preimage_basicOpen, MvPolynomial.renameGraded_apply,
    MvPolynomial.rename_X, Equiv.symm_apply_apply]

/-- The standard open of the variable `X i` pulls back, along the inverse renaming of the
coordinates along `e`, to the standard open of `X (e i)`. -/
@[simp]
theorem polynomialIsoOfEquiv_inv_preimage_basicOpen (e : σ ≃ τ) (i : σ) :
    (polynomialIsoOfEquiv R e).inv ⁻¹ᵁ
        basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) =
      basicOpen (MvPolynomial.homogeneousSubmodule τ R) (MvPolynomial.X (e i)) := by
  rw [polynomialIsoOfEquiv_inv, map_preimage_basicOpen, MvPolynomial.renameGraded_apply,
    MvPolynomial.rename_X]

end Reindex

/-- A polynomial projective spectrum on finitely many coordinates is projective over the base. -/
instance isProjectiveOver_polynomial [Finite σ] :
    (Proj (MvPolynomial.homogeneousSubmodule σ R)).IsProjectiveOver R := by
  have : Module.Finite R (σ →₀ R) := Module.Finite.finsupp
  exact Scheme.IsProjectiveOver.of_isClosedImmersion R
    (Finsupp.basisSingleOne : Module.Basis σ R (σ →₀ R)).projSymmetricAlgebraIsoPolynomial.inv


section Charts

/-- The standard affine cover of a polynomial projective spectrum. -/
noncomputable abbrev polynomialAffineOpenCover :
    (Proj (homogeneousSubmodule σ R)).AffineOpenCover :=
  affineOpenCoverOfIrrelevantLESpan _ (X : σ → MvPolynomial σ R)
    (fun i ↦ (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i))
    (fun _ ↦ one_pos) (irrelevant_eq_span_X σ R).le

variable {σ}

/-- Each standard coordinate open of polynomial projective space is affine. -/
theorem isAffineOpen_basicOpen_X {ι : Type*} (i : ι) :
    IsAffineOpen (basicOpen (homogeneousSubmodule ι R) (X i)) :=
  isAffineOpen_basicOpen _ _ (X_mem_homogeneousSubmodule i) one_pos

/-- Two coordinate charts representing the same projective morphism have normalized
coordinates differing by one unit on the source scheme. -/
theorem awayXRatio_rescaling {Z : Scheme.{u}} (i k : σ)
    (p : Z ⟶ Spec (.of (Away (homogeneousSubmodule σ R) (X i))))
    (q : Z ⟶ Spec (.of (Away (homogeneousSubmodule σ R) (X k))))
    (h : p ≫ awayι _ (X i) ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)) one_pos =
      q ≫ awayι _ (X k) ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R k)) one_pos) :
    ∃ c : Γ(Z, ⊤)ˣ, ∀ l,
      ((Scheme.ΓSpecIso _).inv ≫ q.appTop).hom (awayXRatio k l) =
        c * ((Scheme.ΓSpecIso _).inv ≫ p.appTop).hom (awayXRatio i l) := by
  have hu := isUnit_appTop_awayMk (homogeneousSubmodule σ R) one_pos
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)) ((mem_homogeneousSubmodule _
      _).mpr (isHomogeneous_X R k)) p q h
  refine ⟨hu.unit, fun l ↦ ?_⟩
  rw [IsUnit.unit_spec, mul_comm]
  simp only [awayXRatio_def]
  exact appTop_awayMk_eq_mul _ one_pos ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i))
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R k)) p q h (X l)
    (by simpa using isHomogeneous_X R l)

/-- Pulling a projective coordinate open back along an affine chart tests the
corresponding normalized coordinate on global sections. -/
theorem preimage_basicOpen_X {Z : Scheme.{u}} (i k : σ)
    (p : Z ⟶ Spec (.of (Away (homogeneousSubmodule σ R) (X i)))) :
    (p ≫ awayι _ (X i) ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)) one_pos) ⁻¹ᵁ
        basicOpen (homogeneousSubmodule σ R) (X k) =
      Z.basicOpen (((Scheme.ΓSpecIso _).inv ≫ p.appTop).hom (awayXRatio i k)) := by
  rw [Scheme.Hom.comp_preimage, awayι_preimage_basicOpen _
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i)) one_pos
      ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R k)) one_pos,
    TauCeti.MvPolynomial.isLocalizationElem_X (R := R) i k]
  refine (congrArg (p ⁻¹ᵁ ·) (basicOpen_eq_of_affine
    (R := CommRingCat.of (Away (homogeneousSubmodule σ R) (X i)))
    (awayXRatio (R := R) i k)).symm).trans ?_
  exact Scheme.preimage_basicOpen _ _

end Charts

end AlgebraicGeometry.Proj
