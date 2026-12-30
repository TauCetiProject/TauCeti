/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance

/-!
# The adjoint representation of the group of points

For a commutative Hopf algebra `A` over a commutative ring `R` and a commutative `R`-algebra `B`,
the `B`-points `WithConv (A →ₐ[R] B)` of the affine group `Spec A` act on its `B`-valued Lie
algebra `Derivation R A (TauCeti.Bialgebra.CounitAlgebra R A B)`. `Derivation.adRepresentation`
is this action for points with values in the counit algebra `CounitAlgebra R A B`, a copy of `B`;
here it is read on points with values in `B` itself.

No finiteness or smoothness of `A` is needed for the action. When the cotangent space at the
identity is finite projective, `Derivation.adjointPointRepresentation` is the same action on the
scalar extension of the Lie algebra over `R`, and unipotent points act by unipotent operators.

## Main declarations

* `Derivation.adjointRepresentation R A B`: the adjoint representation of the `B`-points on the
  `B`-valued Lie algebra.
* `Derivation.adjointRepresentation_eq_trivial_of_isCocomm`: it is trivial for a commutative group.
* `Derivation.adjointRepresentation_eq_one_of_isCentralPoint`: central points act trivially.
* `Derivation.adjointRepresentation_eq_conj_endOfPoint`: when the cotangent space is finite
  projective, it is the action of points on the adjoint comodule.
* `Derivation.adDerivation_pointsMulEquiv_symm`: the same action for a point transported along
  `TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv`.
* `Derivation.adjointRepresentation_mapValue_ofId_apply`: a rational point acts on the `B`-valued
  Lie algebra by the differential of conjugation by it.
* `Derivation.mapValue_adjointRepresentation`: it is natural in the coefficient algebra `B`.
* `Derivation.derivationComp_adjointRepresentation`: it is natural in the affine group.
* `TauCeti.HopfAlgebra.IsUnipotentPoint.isNilpotent_adjointRepresentation_sub_one`:
  `Ad(u) - 1` is nilpotent for a unipotent point `u`, if the cotangent space at the identity is
  finite projective.
-/

public section

open TauCeti WithConv

namespace Derivation

variable (R A B : Type*) [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B] [Algebra R B]

/-- The adjoint representation of the group of `B`-points of the affine group `Spec A` on its
`B`-valued Lie algebra. -/
noncomputable def adjointRepresentation :
    Representation B (WithConv (A →ₐ[R] B)) (Derivation R A (Bialgebra.CounitAlgebra R A B)) :=
  (adRepresentation B).comp (pointInCounitAlgebra B)

/-- The adjoint representation is `Derivation.adRepresentation`, read on points with values in the
coefficient algebra. -/
theorem adjointRepresentation_def :
    adjointRepresentation R A B = (adRepresentation B).comp (pointInCounitAlgebra B) :=
  (rfl)

variable {R A B}

@[simp]
theorem adjointRepresentation_apply (g : WithConv (A →ₐ[R] B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    adjointRepresentation R A B g d = adDerivation B (pointInCounitAlgebra B g) d := by
  rw [adjointRepresentation_def, MonoidHom.comp_apply, adRepresentation_apply]

/-- `Derivation.adjointRepresentation_apply` for a point transported to the counit algebra along
`TauCeti.Bialgebra.CounitAlgebra.pointsMulEquiv`. -/
theorem adDerivation_pointsMulEquiv_symm (g : WithConv (A →ₐ[R] B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R A B).symm g) d =
      adjointRepresentation R A B g d := by
  rw [adjointRepresentation_apply, pointInCounitAlgebra_eq_pointsMulEquiv_symm]

/-- The adjoint action of a rational point on tangent vectors with values in any algebra `B` is the
differential of conjugation by it. -/
theorem adjointRepresentation_mapValue_ofId_apply
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) (g : WithConv (A →ₐ[R] R)) :
    adjointRepresentation R A B (AlgHom.mapValue (Algebra.ofId R B) g) d =
      derivationComp (B := B) (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom d := by
  rw [derivationComp_pointConjugationBialgEquiv, adjointRepresentation_apply,
    pointInCounitAlgebra_mapValue, ← mapValue_ofId_eq_pointInCounitAlgebra,
    AlgHom.mapValue_mapValue, Algebra.comp_ofId]

/-- The adjoint representation of a commutative affine group is trivial. -/
theorem adjointRepresentation_eq_trivial_of_isCocomm [Coalgebra.IsCocomm R A] :
    adjointRepresentation R A B = Representation.trivial B _ _ := by
  ext g d : 2
  rw [adjointRepresentation_apply, adDerivation_eq_self_of_isCocomm, Representation.trivial_apply]

/-- **Central points act trivially on the Lie algebra**, for points with values in any commutative
`R`-algebra. -/
theorem adjointRepresentation_eq_one_of_isCentralPoint {g : WithConv (A →ₐ[R] B)}
    (hg : HopfAlgebra.IsCentralPoint g) : adjointRepresentation R A B g = 1 := by
  have h : pointInCounitAlgebra B g =
      AlgHom.mapValue (Bialgebra.CounitAlgebra.algEquivSelf R A B).symm.toAlgHom g := by
    rw [AlgHom.mapValue_apply]
    ext x
    exact (pointInCounitAlgebra_apply B g x).trans
      (Bialgebra.CounitAlgebra.algEquivSelf_symm_apply R A B _).symm
  refine LinearMap.ext fun d ↦ ?_
  rw [adjointRepresentation_apply, one_apply_eq_self, h]
  exact adDerivation_eq_self_of_isCentralPoint d (hg.mapValue _)

/-- The adjoint representation on `B`-valued tangent vectors is the action of the `B`-points on the
scalar extension of the adjoint comodule. -/
theorem adjointRepresentation_eq_conj_endOfPoint
    [Module.Finite R (Bialgebra.CotangentSpace R A)]
    [Module.Projective R (Bialgebra.CotangentSpace R A)] (g : WithConv (A →ₐ[R] B)) :
    letI := adjointComodule (R := R) (H := A)
    adjointRepresentation R A B g = (tangentScalarExtensionEquiv (R := R) (A := A) (B := B)).conj
      (Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R A)) g.ofConv) := by
  let _ := adjointComodule (R := R) (H := A)
  refine LinearMap.ext fun d ↦ ?_
  obtain ⟨x, rfl⟩ := (tangentScalarExtensionEquiv (R := R) (A := A) (B := B)).surjective d
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    ← adDerivation_pointsMulEquiv_symm]
  exact adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv g x

/-- **The adjoint representation is natural in the coefficient algebra**: extending the values of
a point and of a tangent vector along `φ : B →ₐ[R] C` commutes with the adjoint action. -/
theorem mapValue_adjointRepresentation {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (g : WithConv (A →ₐ[R] B)) (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    mapValue φ (adjointRepresentation R A B g d) =
      adjointRepresentation R A C (AlgHom.mapValue φ g) (mapValue φ d) := by
  rw [adjointRepresentation_apply, adjointRepresentation_apply, mapValue_adDerivation,
    pointInCounitAlgebra_mapValue]

/-- **The adjoint representation is natural in the affine group**: the differential of a
homomorphism of affine groups, given by `f` on coordinates, intertwines the adjoint actions of a
point and of its image. -/
theorem derivationComp_adjointRepresentation {A' : Type*} [CommRing A'] [HopfAlgebra R A']
    (f : A' →ₐc[R] A) (g : WithConv (A →ₐ[R] B))
    (d : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    derivationComp (B := B) f (adjointRepresentation R A B g d) =
      adjointRepresentation R A' B (BialgHom.mapDomain f g) (derivationComp (B := B) f d) := by
  rw [← adDerivation_pointsMulEquiv_symm, ← adDerivation_pointsMulEquiv_symm,
    derivationComp_adDerivation, Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply]

/-- **Unipotent points act unipotently in the adjoint representation**: `Ad(u) - 1` is nilpotent for
a unipotent point `u`, with values in any algebra, of an affine group with finite projective
cotangent space at the identity. -/
theorem _root_.TauCeti.HopfAlgebra.IsUnipotentPoint.isNilpotent_adjointRepresentation_sub_one
    [Module.Finite R (Bialgebra.CotangentSpace R A)]
    [Module.Projective R (Bialgebra.CotangentSpace R A)] {u : WithConv (A →ₐ[R] B)}
    (hu : HopfAlgebra.IsUnipotentPoint u) : IsNilpotent (adjointRepresentation R A B u - 1) := by
  let _ := adjointComodule (R := R) (H := A)
  let e := tangentScalarExtensionEquiv (R := R) (A := A) (B := B)
  -- `Ad(u)` is the action of `u` on the adjoint comodule, which is finitely generated.
  have hAd : adjointRepresentation R A B u = e.conjRingEquiv
      (Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R A)) u.ofConv) := by
    refine LinearMap.ext fun d ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective d
    rw [LinearEquiv.conjRingEquiv_apply_apply, e.symm_apply_apply, adjointRepresentation_apply]
    exact (tangentScalarExtensionEquiv_adjointComodule_endOfPoint (.of R B) u x).symm
  rw [hAd, ← map_one e.conjRingEquiv, ← map_sub e.conjRingEquiv]
  exact (hu.isNilpotent_endOfPoint_sub_one _).map e.conjRingEquiv

end Derivation
