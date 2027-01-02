/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.RepresentationTheory.Charpoly
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.RingTheory.Finiteness.Pi

/-!
# The determinant of the adjoint representation as a rational character

Let `G = Spec H` be an affine group over a commutative ring `R` whose cotangent space at the
identity is finite free, so that the Lie algebra `𝔤` of `G` is finite free as well. The determinant
of the adjoint action of `G` on `𝔤` is a character `G → 𝔾ₘ`, that is, a group-like element of `H`.
This file defines that character and identifies its value at a point `g ∈ G(A)` with the determinant
of `Ad(g)` on the `A`-valued Lie algebra.

Up to inversion this is the character by which `G` acts, under conjugation, on its invariant
differential forms of top degree.

## Main definitions

* `Derivation.adjointDeterminant R H`: the character `det Ad` of `Spec H`.

## Main results

* `Derivation.val_adjointDeterminant`: it is the determinant of the matrix of coefficients of the
  adjoint representation in any finite basis.
* `Derivation.characterValue_adjointDeterminant`: its value at a point `g` is `det Ad(g)`.
* `Derivation.det_adjointActionHom`: `Ad(g)` has the same determinant on the scalar extension of
  the Lie algebra.
* `Derivation.det_dualCotangentMap_pointConjugationBialgEquiv`: for a rational point `g`, it is the
  determinant of the differential of conjugation by `g`.
* `Derivation.detChar_adjointRepresentation_baseChangePointsMulEquiv`: `det Ad` does not change when
  an `A`-valued point of `G` is regarded as an `A`-valued point of the base change of `G` to `A`.
* `Derivation.adjointDeterminant_eq_one_of_isCocomm`: it is trivial for a commutative group.
* `Derivation.detChar_adjointRepresentation_eq_one_of_not_finite`: the convention in infinite rank.
* `Derivation.mapGroupLike_adjointDeterminant`: it is compatible with homomorphisms whose
  differential is bijective.

## References

* T. A. Springer, *Linear Algebraic Groups*, §4.4.
-/

public section

open TauCeti WithConv
open scoped TensorProduct

namespace Derivation

section DetChar

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]

/-- **The determinant of the adjoint action along a homomorphism with bijective differential.** If
the differential of a homomorphism of affine groups, given by `f` on coordinates, is bijective on
`B`-valued tangent vectors, then `Ad` has the same determinant at a point and at its image. -/
theorem detChar_adjointRepresentation_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    (f : H' →ₐc[R] H) (hf : Function.Bijective (derivationComp (B := B) f))
    (g : WithConv (H →ₐ[R] B)) :
    (adjointRepresentation R H' B).detChar (f.mapDomain g) =
      (adjointRepresentation R H B).detChar g := by
  -- The differential is linear over `B` as a morphism of Lie algebras.
  let e := LinearEquiv.ofBijective (derivationCompLieHom (B := B) f).toLinearMap <| by
    simpa [Function.Bijective, Function.Injective, Function.Surjective] using hf
  have he (d) : e d = derivationComp (B := B) f d := derivationCompLieHom_apply f d
  let φ : (adjointRepresentation R H B).Equiv
      ((adjointRepresentation R H' B).comp (BialgHom.mapDomain f)) := .mk e fun g ↦ by
    ext1 d
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidHom.comp_apply, he,
      derivationComp_adjointRepresentation]
  rw [φ.detChar_eq, Representation.detChar_comp, MonoidHom.comp_apply]

/-- **The determinant of the differential of conjugation** by a rational point `g`, on the dual of
the cotangent space at the identity, is the determinant of `Ad(g)`. -/
theorem det_dualCotangentMap_pointConjugationBialgEquiv (g : WithConv (H →ₐ[R] R)) :
    LinearMap.det (dualCotangentMap (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom) =
      LinearMap.det (adjointRepresentation R H R g) := by
  rw [← LinearMap.det_conj _ (cotangentLinearEquiv (R := R) (A := H) (B := R))]
  congr 1
  ext1 d
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, cotangentLinearEquiv_dualCotangentMap,
    LinearEquiv.apply_symm_apply, derivationComp_pointConjugationBialgEquiv,
    mapValue_ofId_eq_pointInCounitAlgebra, adjointRepresentation_apply]

/-- **The determinant of the adjoint action is compatible with base change of the group**: a
`B`-valued point of `Spec H` and the corresponding `B`-valued point of the base change
`Spec (B ⊗[R] H)` have the same `det Ad`. -/
@[simp]
theorem detChar_adjointRepresentation_baseChangePointsMulEquiv (g : WithConv (H →ₐ[R] B)) :
    (adjointRepresentation B (B ⊗[R] H) B).detChar (AlgHom.baseChangePointsMulEquiv g) =
      (adjointRepresentation R H B).detChar g := by
  let φ : (adjointRepresentation R H B).Equiv ((adjointRepresentation B (B ⊗[R] H) B).comp
      (AlgHom.baseChangePointsMulEquiv (K := B)).toMonoidHom) :=
    .mk (tangentBaseChangeLieEquiv (R := R) (H := H) (K := B)).toLinearEquiv fun g ↦ by
      ext1 d
      have h := tangentBaseChangeLieEquiv_adDerivation g d
      rwa [adDerivation_pointsMulEquiv_symm, derivationComp_pointConjugationBialgEquiv,
        mapValue_ofId_eq_pointInCounitAlgebra, ← adjointRepresentation_apply] at h
  rw [φ.detChar_eq, Representation.detChar_comp, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- The adjoint action on the scalar extension `A ⊗[R] 𝔤` of the Lie algebra has the same
determinant as the adjoint action on the `A`-valued Lie algebra. -/
theorem det_adjointActionHom [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] (A : CommAlgCat R)
    (g : HopfAlgebra.points (R := R) (H := H) A) :
    LinearMap.det (adjointActionHom A g).val = LinearMap.det (adjointRepresentation R H A g) := by
  let e := tangentScalarExtensionEquiv (R := R) (A := H) (B := A)
  rw [← LinearMap.det_conj (adjointActionHom A g).val e]
  congr 1
  ext1 d
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, tangentScalarExtensionEquiv_adjointActionHom,
    LinearEquiv.apply_symm_apply, adjointRepresentation_apply]

/-- If the cotangent space at the identity is free of infinite rank, the determinant of the adjoint
representation takes the value `1` that `LinearMap.det` assigns to a module without a finite
basis. -/
theorem detChar_adjointRepresentation_eq_one_of_not_finite
    [Module.Free R (Bialgebra.CotangentSpace R H)]
    (h : ¬ Module.Finite R (Bialgebra.CotangentSpace R H)) :
    (adjointRepresentation R H B).detChar = 1 := by
  cases subsingleton_or_nontrivial B
  · exact Subsingleton.elim _ _
  let b := Module.Free.chooseBasis R (Bialgebra.CotangentSpace R H)
  have hι : Infinite (Module.Free.ChooseBasisIndex R (Bialgebra.CotangentSpace R H)) :=
    not_finite_iff_infinite.1 fun _ ↦ h (.of_basis b)
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  rw [Representation.coe_detChar_apply, one_apply, Units.val_one]
  -- The tangent vectors are the families of elements of `B` indexed by a basis.
  exact LinearMap.det_eq_one_of_not_module_finite (fun _ ↦ Module.not_finite_pi_of_infinite
    (.equiv ((b.constr B).trans (cotangentLinearEquiv (R := R) (A := H) (B := B))).symm)) _

end DetChar

section AdjointDeterminant

variable (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)] [Module.Free R (Bialgebra.CotangentSpace R H)]

/-- The **adjoint determinant** of an affine group `Spec H` whose cotangent space at the identity
is finite free: the character `g ↦ det (Ad g)`, as a group-like element of `H`. -/
noncomputable def adjointDeterminant : GroupLike R H :=
  letI := adjointComodule (R := R) (H := H)
  ⟨(Comodule.coefficientMatrix (C := H)
      (Module.Free.chooseBasis R (Module.Dual R (Bialgebra.CotangentSpace R H)))).det,
    Comodule.isGroupLikeElem_det_coefficientMatrix _⟩

variable {R H} {A : Type*} [CommRing A] [Algebra R A]

/-- The value of a point at the determinant of the matrix of coefficients of the adjoint
representation, in any finite basis, is the determinant of `Ad`. -/
private theorem ofConv_det_coefficientMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (Module.Dual R (Bialgebra.CotangentSpace R H)))
    (g : WithConv (H →ₐ[R] A)) :
    (letI := adjointComodule (R := R) (H := H)
     g.ofConv (Comodule.coefficientMatrix (C := H) b).det) =
      LinearMap.det (adjointRepresentation R H A g) := by
  let := adjointComodule (R := R) (H := H)
  rw [← det_adjointActionHom (.of R A) g,
    ← LinearMap.ext (adjointComodule_endOfPoint_eq_adjointActionHom (.of R A) g),
    ← LinearMap.det_toMatrix (b.baseChange A), Comodule.toMatrix_endOfPoint, AlgHom.map_det,
    AlgHom.mapMatrix_apply]

/-- **The value of the adjoint determinant** at a point `g` is the determinant of `Ad g` on the
Lie algebra with values in the coefficient algebra. -/
@[simp]
theorem characterValue_adjointDeterminant (g : WithConv (H →ₐ[R] A)) :
    (adjointDeterminant R H).characterValue A g = (adjointRepresentation R H A).detChar g :=
  Units.ext <| by
    rw [GroupLike.val_characterValue, Representation.coe_detChar_apply, adjointDeterminant,
      ofConv_det_coefficientMatrix]

/-- A character of `Spec H` is the adjoint determinant as soon as its value at the universal point
is the determinant of the adjoint action of that point. -/
theorem eq_adjointDeterminant_iff {χ : GroupLike R H} :
    χ = adjointDeterminant R H ↔
      (χ : H) = LinearMap.det (adjointRepresentation R H H (toConv (AlgHom.id R H))) := by
  rw [← Representation.coe_detChar_apply, ← characterValue_adjointDeterminant,
    GroupLike.val_characterValue, ofConv_toConv, AlgHom.id_apply, GroupLike.val_inj]

/-- The adjoint determinant is the determinant of the matrix of coefficients of the adjoint
representation in any finite basis of the Lie algebra. -/
theorem val_adjointDeterminant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R (Module.Dual R (Bialgebra.CotangentSpace R H))) :
    (adjointDeterminant R H : H) =
      letI := adjointComodule (R := R) (H := H)
      (Comodule.coefficientMatrix (C := H) b).det :=
  (eq_adjointDeterminant_iff.1 rfl).trans
    (ofConv_det_coefficientMatrix b (toConv (AlgHom.id R H))).symm

/-- **The adjoint determinant along a homomorphism with bijective differential**, such as an
isomorphism or an étale isogeny: it is the restriction of the adjoint determinant of the target.
Bijectivity is asked for tangent vectors with values in the coordinate algebra, where the universal
point acts. -/
theorem mapGroupLike_adjointDeterminant {H' : Type*} [CommRing H'] [HopfAlgebra R H']
    [Module.Finite R (Bialgebra.CotangentSpace R H')]
    [Module.Free R (Bialgebra.CotangentSpace R H')]
    (f : H' →ₐc[R] H) (hf : Function.Bijective (derivationComp (B := H) f)) :
    f.mapGroupLike (adjointDeterminant R H') = adjointDeterminant R H := by
  rw [eq_adjointDeterminant_iff, ← Representation.coe_detChar_apply,
    ← detChar_adjointRepresentation_mapDomain f hf, ← characterValue_adjointDeterminant,
    GroupLike.characterValue_mapDomain, GroupLike.val_characterValue, ofConv_toConv,
    AlgHom.id_apply]

/-- The adjoint determinant of a commutative group is trivial. -/
@[simp]
theorem adjointDeterminant_eq_one_of_isCocomm [Coalgebra.IsCocomm R H] :
    adjointDeterminant R H = 1 := by
  rw [eq_comm, eq_adjointDeterminant_iff, adjointRepresentation_eq_trivial_of_isCocomm]
  simp [Representation.isTrivial_def]

end AdjointDeterminant

end Derivation
