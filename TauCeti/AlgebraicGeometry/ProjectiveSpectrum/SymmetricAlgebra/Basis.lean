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
# Equivariance of the projective spectrum of a symmetric algebra in a basis

A basis `b` of an `R`-module `M`, indexed by `ι`, identifies the projective spectrum
`Proj (Sym_R M)` of the module of homogeneous coordinates `M` with the polynomial projective space
`Proj R[Xᵢ | i ∈ ι]`, over `Spec R` (`Module.Basis.projSymmetricAlgebraIsoPolynomial`).

For finite `ι` this identification is equivariant. A linear equivalence `e : M ≃ₗ[R] N` acts
`Proj (Sym_R N) ⟶ Proj (Sym_R M)` by pulling coordinates back along `e`
(`AlgebraicGeometry.Proj.symmetricAlgebraMapIso`), and an invertible matrix `g` acts on
`Proj R[Xᵢ]` by the substitution `p(X) ↦ p(gᵀ X)`
(`Matrix.GeneralLinearGroup.polynomialProjHomeomorph`). For bases `b` of `M` and `c` of `N` with
the same index type, the basis isomorphisms carry the first action of `e` to the second action of
the matrix `e.toMatrixGL b c` of `e` in `b` and `c`, as morphisms of schemes
(`Module.Basis.symmetricAlgebraMapIso_hom_comp_projSymmetricAlgebraIsoPolynomial_hom`) and hence
on points (`Module.Basis.projSymmetricAlgebraIsoPolynomial_hom_symmetricAlgebraMapIso_hom`). So a
subset of `Proj (Sym_R M)` is stable under a linear automorphism `e` exactly when its image in
`Proj R[Xᵢ]` is stable under the matrix of `e`.

This transports the projective transformations preserving the image of a curve, which arise as
linear automorphisms of a Riemann–Roch space `L(D)` acting on `Proj (Sym_k L(D))`, to the
coordinate projective space, on which setwise stabilizers of closed subsets are described by the
forms of one degree vanishing on them.

## Main declarations

* `Module.Basis.symmetricAlgebraMapIso_hom_comp_projSymmetricAlgebraIsoPolynomial_hom`: the basis
  isomorphisms intertwine a linear equivalence with its matrix, as morphisms of schemes.
* `Module.Basis.projSymmetricAlgebraIsoPolynomial_hom_symmetricAlgebraMapIso_hom`: the same
  intertwining on points.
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

variable {R M N ι : Type u} [CommRing R] [Fintype ι] [DecidableEq ι]

section Equivalence

variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- **The basis isomorphisms are equivariant.** Pulling homogeneous coordinates back along a linear
equivalence `e : M ≃ₗ[R] N` corresponds, on the polynomial projective space, to the projective
transformation of the matrix `e.toMatrixGL b c` of `e` in the bases `b` of `M` and `c` of `N`. This
is an equality of morphisms of schemes `Proj (Sym_R N) ⟶ Proj R[Xᵢ]`. -/
@[reassoc]
theorem symmetricAlgebraMapIso_hom_comp_projSymmetricAlgebraIsoPolynomial_hom (b : Basis ι R M)
    (c : Basis ι R N) (e : M ≃ₗ[R] N) :
    (Proj.symmetricAlgebraMapIso R e).hom ≫ b.projSymmetricAlgebraIsoPolynomial.hom =
      c.projSymmetricAlgebraIsoPolynomial.hom ≫
        (Proj.mapIso (e.toMatrixGL b c : Matrix ι ι R).polynomialActionGraded
          (((e.toMatrixGL b c)⁻¹ : GL ι R) : Matrix ι ι R).polynomialActionGraded
          (fun p ↦ by
            simpa only [inv_inv] using
              Matrix.GeneralLinearGroup.polynomialActionGraded_inv_apply (e.toMatrixGL b c)⁻¹ p)
          (Matrix.GeneralLinearGroup.polynomialActionGraded_inv_apply (e.toMatrixGL b c))).hom := by
  -- Both sides are induced by graded maps `R[Xᵢ] → Sym_R N`, which agree by the comparison of
  -- `Sym e` with the matrix substitution in the coordinates of `b` and `c`.
  rw [Proj.mapIso_hom, Proj.symmetricAlgebraMapIso_hom, projSymmetricAlgebraIsoPolynomial_hom,
    projSymmetricAlgebraIsoPolynomial_hom, ← Proj.map_comp, ← Proj.map_comp]
  exact Proj.map_congr (GradedRingHom.ext fun p ↦
    (SymmetricAlgebra.equivMvPolynomial c).injective (by
      simp [SymmetricAlgebra.equivMvPolynomial_map_eq_polynomialAction_toMatrix b c])) _ _

/-- The pointwise form of
`Module.Basis.symmetricAlgebraMapIso_hom_comp_projSymmetricAlgebraIsoPolynomial_hom`: pulling
homogeneous coordinates back along a linear equivalence `e` corresponds, on the polynomial
projective space, to the projective transformation of the matrix of `e` in the bases `b` and
`c`. -/
theorem projSymmetricAlgebraIsoPolynomial_hom_symmetricAlgebraMapIso_hom (b : Basis ι R M)
    (c : Basis ι R N) (e : M ≃ₗ[R] N) (x : Proj (homogeneousSubmodule R N)) :
    b.projSymmetricAlgebraIsoPolynomial.hom ((Proj.symmetricAlgebraMapIso R e).hom x) =
      Matrix.GeneralLinearGroup.polynomialProjHomeomorph (e.toMatrixGL b c)
        (c.projSymmetricAlgebraIsoPolynomial.hom x) := by
  refine Eq.trans ?_
    (Matrix.GeneralLinearGroup.polynomialProjHomeomorph_apply (e.toMatrixGL b c) _).symm
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    symmetricAlgebraMapIso_hom_comp_projSymmetricAlgebraIsoPolynomial_hom b c e]

/-- The image under the basis isomorphism of the image of a set under a linear equivalence is the
image under the projective transformation of its matrix. -/
theorem image_projSymmetricAlgebraIsoPolynomial_hom_image_symmetricAlgebraMapIso_hom
    (b : Basis ι R M) (c : Basis ι R N) (e : M ≃ₗ[R] N)
    (Z : Set (Proj (homogeneousSubmodule R N))) :
    b.projSymmetricAlgebraIsoPolynomial.hom '' ((Proj.symmetricAlgebraMapIso R e).hom '' Z) =
      Matrix.GeneralLinearGroup.polynomialProjHomeomorph (e.toMatrixGL b c) ''
        (c.projSymmetricAlgebraIsoPolynomial.hom '' Z) :=
  Set.image_comm (projSymmetricAlgebraIsoPolynomial_hom_symmetricAlgebraMapIso_hom b c e)

end Equivalence

section Automorphism

variable [AddCommGroup M] [Module R M]

/-- A set of points of `Proj (Sym_R M)` is stable under the linear automorphism `e` exactly when its
image in the polynomial projective space is stable under the projective transformation of the
matrix of `e` in the basis `b`. -/
theorem image_symmetricAlgebraMapIso_hom_eq_iff (b : Basis ι R M) (e : M ≃ₗ[R] M)
    (Z : Set (Proj (homogeneousSubmodule R M))) :
    (Proj.symmetricAlgebraMapIso R e).hom '' Z = Z ↔
      Matrix.GeneralLinearGroup.polynomialProjHomeomorph (b.toGL e) ''
          (b.projSymmetricAlgebraIsoPolynomial.hom '' Z) =
        b.projSymmetricAlgebraIsoPolynomial.hom '' Z := by
  rw [← LinearEquiv.toMatrixGL_eq_toGL,
    ← image_projSymmetricAlgebraIsoPolynomial_hom_image_symmetricAlgebraMapIso_hom]
  exact (Set.image_eq_image b.projSymmetricAlgebraIsoPolynomial.hom.homeomorph.injective).symm

end Automorphism

end Module.Basis
