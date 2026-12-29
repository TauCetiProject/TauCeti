/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.LinearAlgebra.Determinant.Quotient

/-!
# The determinant of the adjoint representation

Let `G` be an affine group over a commutative ring `R`, and let `A` be a commutative `R`-algebra.
A point `g ∈ G(A)` acts on the `A`-valued Lie algebra of `G` by `Ad g`. This file studies
`det (Ad g) ∈ A`.

When the cotangent space of `G` at the identity is finite free, `g ↦ det (Ad g)` is a character of
`G`: it is evaluation of the determinant of the coefficient matrix of the adjoint comodule, which is
group-like. The determinant is multiplicative along a homomorphism `G → Q` with surjective
differential and kernel `N`: `det (Ad g)` is the product of the determinant of `g` on `Lie N` and of
the determinant of the adjoint action of the image of `g` on `Lie Q`.

## Main declarations

* `Derivation.adjointRepresentation_eq_one_of_isCentralPoint`: central points act trivially.
* `Derivation.adjointRepresentation_eq_conj_endOfPoint`: the adjoint representation is the action
  of points on the adjoint comodule.
* `Derivation.det_adjointRepresentation`: `det (Ad g)` is the value at `g` of the determinant of the
  coefficient matrix of the adjoint comodule.
* `TauCeti.CommHopfAlgCat.det_adjointRepresentation_eq_mul`: multiplicativity along a homomorphism
  with surjective differential.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open TauCeti WithConv
open scoped TensorProduct

namespace Derivation

universe u v w

variable {R : Type u} {H : Type v} {A : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A]

/-- **Central points act trivially on the Lie algebra**, for points with values in any commutative
`R`-algebra. -/
theorem adjointRepresentation_eq_one_of_isCentralPoint {g : WithConv (H →ₐ[R] A)}
    (hg : HopfAlgebra.IsCentralPoint g) : adjointRepresentation R H A g = 1 := by
  have h : pointInCounitAlgebra A g =
      AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R H A).symm.toAlgHom g := by
    rw [AlgHom.mapValue_apply]
    ext x
    exact (pointInCounitAlgebra_apply A g x).trans
      (Bialgebra.CounitAlgebra.algEquivSelf_symm_apply R H A _).symm
  refine LinearMap.ext fun d ↦ ?_
  rw [adjointRepresentation_apply, one_apply_eq_self, h]
  exact adDerivation_eq_self_of_isCentralPoint d (hg.mapValue _)

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The adjoint representation on `A`-valued tangent vectors is the action of the `A`-points on the
scalar extension of the adjoint comodule. -/
theorem adjointRepresentation_eq_conj_endOfPoint (g : WithConv (H →ₐ[R] A)) :
    letI := adjointComodule (R := R) (H := H)
    adjointRepresentation R H A g = (tangentScalarExtensionEquiv (R := R) (A := H) (B := A)).conj
      (Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H)) g.ofConv) := by
  let _ := adjointComodule (R := R) (H := H)
  refine LinearMap.ext fun d ↦ ?_
  obtain ⟨x, rfl⟩ := (tangentScalarExtensionEquiv (R := R) (A := H) (B := A)).surjective d
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    ← adDerivation_pointsMulEquiv_symm]
  exact adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv g x

/-- **The determinant of the adjoint representation is a character**: at a point `g` it is the value
of the determinant of the coefficient matrix of the adjoint comodule. This determinant is group-like
by `TauCeti.Comodule.isGroupLikeElem_det_coefficientMatrix`. -/
theorem det_adjointRepresentation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (Module.Dual R (Bialgebra.CotangentSpace R H)))
    (g : WithConv (H →ₐ[R] A)) :
    letI := adjointComodule (R := R) (H := H)
    LinearMap.det (adjointRepresentation R H A g) =
      g.ofConv (Comodule.coefficientMatrix (C := H) b).det := by
  let _ := adjointComodule (R := R) (H := H)
  rw [adjointRepresentation_eq_conj_endOfPoint, AlgHom.map_det, AlgHom.mapMatrix_apply,
    ← Comodule.toMatrix_endOfPoint, LinearMap.det_toMatrix]
  exact LinearMap.det_conj _ _

end Derivation

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] {A : Type w} [CommRing A] [Algebra R A]
  {H K : _root_.CommHopfAlgCat.{v} R}

/-- **The adjoint determinant is multiplicative along a quotient.** Let `f` be the coordinate map of
a homomorphism `G → Q` of affine groups with kernel `N`, whose differential on `A`-valued tangent
vectors is surjective. For `g ∈ G(A)` with image `q ∈ Q(A)`, the determinant of `Ad g` on `Lie G` is
the determinant of `Ad g` on `Lie N` times the determinant of `Ad q` on `Lie Q`. The cotangent
spaces of `Q` and `N` at the identity are assumed to be finite free, as they are over a field. -/
theorem det_adjointRepresentation_eq_mul (f : H ⟶ K)
    [Module.Finite R (Bialgebra.CotangentSpace R H)] [Module.Free R (Bialgebra.CotangentSpace R H)]
    [Module.Finite R (Bialgebra.CotangentSpace R (K ⧸ (kernelHopfIdeal f).toIdeal))]
    [Module.Free R (Bialgebra.CotangentSpace R (K ⧸ (kernelHopfIdeal f).toIdeal))]
    (hf : Function.Surjective (derivationCompLieHom (B := A) f.hom)) (g : WithConv (K →ₐ[R] A)) :
    LinearMap.det (Derivation.adjointRepresentation R K A g) =
      LinearMap.det ((isNormal_kernelHopfIdeal f).adjointRepresentation A g) *
        LinearMap.det (Derivation.adjointRepresentation R H A (BialgHom.mapDomain f.hom g)) := by
  let I := kernelHopfIdeal f
  let W := (I.lieSubalgebra (B := A)).toSubmodule
  have : Module.Free A (Derivation R H (Bialgebra.CounitAlgebra R H A)) :=
    .of_equiv Derivation.tangentScalarExtensionEquiv
  have : Module.Finite A (Derivation R H (Bialgebra.CounitAlgebra R H A)) :=
    .equiv Derivation.tangentScalarExtensionEquiv
  let e := (Derivation.tangentScalarExtensionEquiv (R := R) (A := K ⧸ I.toIdeal) (B := A)).trans
    (I.quotientLieEquiv (B := A)).toLinearEquiv
  have : Module.Free A W := .of_equiv e
  have : Module.Finite A W := .equiv e
  let D := (derivationCompLieHom (B := A) f.hom).toLinearMap
  have hexact : Function.Exact W.subtype D := by
    refine LinearMap.exact_iff.mpr ?_
    rw [Submodule.range_subtype]
    exact (congrArg LieSubalgebra.toSubmodule (lieSubalgebra_kernelHopfIdeal (B := A) f)).symm
  have : Module.Finite A (Derivation R K (Bialgebra.CounitAlgebra R K A)) := .of_exact hexact hf
  refine LinearMap.det_eq_det_mul_det_of_exact W.injective_subtype hexact hf ?_ ?_
  · exact LinearMap.ext fun d ↦
      ((isNormal_kernelHopfIdeal f).coe_adjointRepresentation_apply g d).symm
  · refine LinearMap.ext fun d ↦ ?_
    simp only [D, LinearMap.comp_apply, LieHom.coe_toLinearMap, derivationCompLieHom_apply]
    exact Derivation.derivationComp_adjointRepresentation f.hom g d

end TauCeti.CommHopfAlgCat
