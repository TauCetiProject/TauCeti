/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Stabilizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# The projective spectrum of a symmetric algebra in a basis

A basis `b` of an `R`-module `M`, indexed by `ι`, identifies the symmetric algebra `Sym_R M` with
the polynomial ring `R[Xᵢ | i ∈ ι]`, degree by degree, sending the generator of `b i` to `Xᵢ`
(`SymmetricAlgebra.equivMvPolynomial`). It therefore identifies the projective spectrum
`Proj (Sym_R M)` of the module of homogeneous coordinates `M` with the polynomial projective space
`Proj R[Xᵢ]`, over `Spec R` (`Module.Basis.projSymmetricAlgebraIsoPolynomial`).

For finite `ι` this identification is equivariant. A linear automorphism `e` of `M` acts on
`Proj (Sym_R M)` by pulling coordinates back along `e`
(`AlgebraicGeometry.Proj.symmetricAlgebraMapIso`), and an invertible matrix `g` acts on
`Proj R[Xᵢ]` by the substitution `p(X) ↦ p(gᵀ X)`
(`Matrix.GeneralLinearGroup.polynomialProjHomeomorph`). The isomorphism carries the first action
of `e` to the second action of the matrix `b.toGL e` of `e` in `b`
(`Module.Basis.projSymmetricAlgebraIsoPolynomial_hom_symmetricAlgebraMapIso_hom`). So a subset of
`Proj (Sym_R M)` is stable under `e` exactly when its image in `Proj R[Xᵢ]` is stable under the
matrix of `e`.

This transports the projective transformations preserving the image of a curve, which arise as
linear automorphisms of a Riemann–Roch space `L(D)` acting on `Proj (Sym_k L(D))`, to the
coordinate projective space, on which setwise stabilizers of closed subsets are described by the
forms of one degree vanishing on them.

## Main declarations

* `Module.Basis.projSymmetricAlgebraIsoPolynomial`: the isomorphism `Proj (Sym_R M) ≅ Proj R[Xᵢ]`
  induced by a basis.
* `Module.Basis.mem_projSymmetricAlgebraIsoPolynomial_hom_asHomogeneousIdeal` and
  `Module.Basis.mem_projSymmetricAlgebraIsoPolynomial_inv_asHomogeneousIdeal`: its effect on
  homogeneous primes.
* `Module.Basis.projSymmetricAlgebraIsoPolynomial_hom_toSpecCoeff`: it lies over `Spec R`.
* `Module.Basis.projSymmetricAlgebraIsoPolynomial_hom_symmetricAlgebraMapIso_hom`: it intertwines
  linear automorphisms with their matrices.
* `Module.Basis.image_symmetricAlgebraMapIso_hom_eq_iff`: a subset is stable under a linear
  automorphism exactly when its image is stable under the matrix.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, second lemma, for the projective transformations preserving a projective curve.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.SymmetricAlgebra

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Module.Basis

universe u

variable {R M ι : Type u} [CommRing R]

section Iso

variable [AddCommMonoid M] [Module R M]

/-- The isomorphism between the projective spectrum `Proj (Sym_R M)` of the module of homogeneous
coordinates `M` and the polynomial projective space `Proj R[Xᵢ]` induced by a basis `b` of `M`
indexed by `ι`. It identifies the coordinate `b i` with the variable `Xᵢ`. -/
noncomputable def projSymmetricAlgebraIsoPolynomial (b : Basis ι R M) :
    Proj (homogeneousSubmodule R M) ≅ Proj (MvPolynomial.homogeneousSubmodule ι R) :=
  Proj.mapIso (SymmetricAlgebra.equivMvPolynomialSymmGraded b)
    (SymmetricAlgebra.equivMvPolynomialGraded b) (fun a ↦ by simp) (fun p ↦ by simp)

/-- A polynomial lies in the homogeneous prime of the image of a point of `Proj (Sym_R M)` exactly
when the corresponding element of the symmetric algebra lies in the prime of that point. -/
@[simp]
theorem mem_projSymmetricAlgebraIsoPolynomial_hom_asHomogeneousIdeal (b : Basis ι R M)
    (x : ProjectiveSpectrum (homogeneousSubmodule R M)) (p : MvPolynomial ι R) :
    p ∈ (b.projSymmetricAlgebraIsoPolynomial.hom x :
        ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι R)).asHomogeneousIdeal ↔
      (SymmetricAlgebra.equivMvPolynomial b).symm p ∈ x.asHomogeneousIdeal := by
  rw [projSymmetricAlgebraIsoPolynomial, Proj.mapIso_hom, Proj.map_asHomogeneousIdeal,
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
  rw [projSymmetricAlgebraIsoPolynomial, Proj.mapIso_inv, Proj.map_asHomogeneousIdeal,
    ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_comap, Ideal.mem_comap]
  simp [HomogeneousIdeal.mem_iff]

/-- The isomorphism induced by a basis lies over `Spec R`: it carries the coefficient morphism of
the polynomial projective space to that of `Proj (Sym_R M)`. -/
@[reassoc (attr := simp)]
theorem projSymmetricAlgebraIsoPolynomial_hom_toSpecCoeff (b : Basis ι R M) :
    b.projSymmetricAlgebraIsoPolynomial.hom ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι R) =
      projToSpec R M := by
  rw [projToSpec_def, ← Proj.toSpecCoeff_def, projSymmetricAlgebraIsoPolynomial, Proj.mapIso_hom]
  exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext (by
    simpa [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap] using
      (SymmetricAlgebra.equivMvPolynomial b).symm.commutes r)

/-- The isomorphism induced by a basis is a morphism of schemes over `Spec R`. -/
instance isOver_projSymmetricAlgebraIsoPolynomial_hom (b : Basis ι R M) :
    b.projSymmetricAlgebraIsoPolynomial.hom.IsOver (Spec (.of R)) :=
  ⟨projSymmetricAlgebraIsoPolynomial_hom_toSpecCoeff b⟩

end Iso

section Equivariance

variable [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- **The basis isomorphism is equivariant.** Pulling homogeneous coordinates back along a linear
automorphism `e` of `M` corresponds, on the polynomial projective space, to the projective
transformation of the matrix `b.toGL e` of `e` in the basis `b`. -/
theorem projSymmetricAlgebraIsoPolynomial_hom_symmetricAlgebraMapIso_hom (b : Basis ι R M)
    (e : M ≃ₗ[R] M) (x : Proj (homogeneousSubmodule R M)) :
    b.projSymmetricAlgebraIsoPolynomial.hom ((Proj.symmetricAlgebraMapIso R e).hom x) =
      Matrix.GeneralLinearGroup.polynomialProjHomeomorph (b.toGL e)
        (b.projSymmetricAlgebraIsoPolynomial.hom x) := by
  refine Eq.trans ?_
    (Matrix.GeneralLinearGroup.polynomialProjHomeomorph_apply (b.toGL e) _).symm
  -- Both sides are induced by graded maps `R[Xᵢ] → Sym_R M`, which agree by the comparison of
  -- `Sym e` with the matrix substitution in the coordinates of `b`.
  rw [Proj.mapIso_hom, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    Proj.symmetricAlgebraMapIso_hom, projSymmetricAlgebraIsoPolynomial, Proj.mapIso_hom,
    ← Proj.map_comp, ← Proj.map_comp]
  exact congr($(Proj.map_congr (GradedRingHom.ext fun p ↦
    (SymmetricAlgebra.equivMvPolynomial b).injective (by
      simp [SymmetricAlgebra.equivMvPolynomial_map_eq_polynomialAction_toMatrix])) _ _) x)

/-- The image under the basis isomorphism of the image of a set under a linear automorphism is the
image under the projective transformation of its matrix. -/
theorem image_projSymmetricAlgebraIsoPolynomial_hom_image_symmetricAlgebraMapIso_hom
    (b : Basis ι R M) (e : M ≃ₗ[R] M) (Z : Set (Proj (homogeneousSubmodule R M))) :
    b.projSymmetricAlgebraIsoPolynomial.hom '' ((Proj.symmetricAlgebraMapIso R e).hom '' Z) =
      Matrix.GeneralLinearGroup.polynomialProjHomeomorph (b.toGL e) ''
        (b.projSymmetricAlgebraIsoPolynomial.hom '' Z) :=
  -- Both sides are the image of `Z` under the composite map, by the pointwise equivariance.
  ((Set.image_image _ _ _).trans (Set.image_congr fun x _ ↦
    projSymmetricAlgebraIsoPolynomial_hom_symmetricAlgebraMapIso_hom b e x)).trans
    (Set.image_image _ _ _).symm

/-- A set of points of `Proj (Sym_R M)` is stable under the linear automorphism `e` exactly when its
image in the polynomial projective space is stable under the projective transformation of the
matrix of `e` in the basis `b`. -/
theorem image_symmetricAlgebraMapIso_hom_eq_iff (b : Basis ι R M) (e : M ≃ₗ[R] M)
    (Z : Set (Proj (homogeneousSubmodule R M))) :
    (Proj.symmetricAlgebraMapIso R e).hom '' Z = Z ↔
      Matrix.GeneralLinearGroup.polynomialProjHomeomorph (b.toGL e) ''
          (b.projSymmetricAlgebraIsoPolynomial.hom '' Z) =
        b.projSymmetricAlgebraIsoPolynomial.hom '' Z :=
  (image_projSymmetricAlgebraIsoPolynomial_hom_image_symmetricAlgebraMapIso_hom b e Z).symm ▸
    (Set.image_injective.mpr
      b.projSymmetricAlgebraIsoPolynomial.hom.homeomorph.injective).eq_iff.symm

end Equivariance

end Module.Basis
