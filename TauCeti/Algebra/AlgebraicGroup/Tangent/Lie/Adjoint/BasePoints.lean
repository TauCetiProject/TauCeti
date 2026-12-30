/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Base-valued rational points act by Lie automorphisms on the tangent Lie algebra

For a commutative Hopf algebra `H` over `R` with finite projective augmentation cotangent space,
`Derivation.adjointLieEquiv` gives the Lie-automorphism action of `A`-valued points on the scalar
extension `A ⊗[R] Lie(G)` for `A : CommAlgCat.{max u v} R`. Specializing along `R → ULift R` and
contracting the scalar factor shows that every base-valued point `g : WithConv (H →ₐ[R] R)` acts
directly on the unextended Lie algebra `Module.Dual R (Bialgebra.CotangentSpace R H)` by a Lie
algebra automorphism (`Derivation.basePointsAdjointLieEquiv`), with `R` and `H` in independent
universes. Consequently, base-valued points carry `sl₂` triples in `Lie(G)` to `sl₂` triples
(`IsSl2Triple.basePointsRepresentation_adjointComodule`).

## Main declarations

* `Derivation.basePointsRepresentation_adjointComodule_bracket`: `basePointsRepresentation` of the
  adjoint comodule preserves the Lie bracket.
* `Derivation.basePointsAdjointLieEquiv`: the Lie algebra automorphism of
  `Module.Dual R (Bialgebra.CotangentSpace R H)` attached to a base-valued point.
* `Derivation.dualCotangentMap_pointConjugationBialgEquiv`: the differential of the inner
  automorphism of a base-valued point is its adjoint action;
  `CommHopfAlgCat.dualCotangentMap_innerConjugationIso` is its categorical form.
* `CommHopfAlgCat.Hom.derivationComp_smul`: conjugating a homomorphism of affine groups by a
  base-valued point changes its differential by the adjoint action.
* `Derivation.cotangentLinearEquiv_basePointsRepresentation`: the adjoint comodule and
  `Derivation.adjointRepresentation` give the same action of a base-valued point.
* `Derivation.basePointsRepresentation_cotangentDualLieEquiv_symm`: the same through
  `Derivation.cotangentDualLieEquiv`, with the action given by `Derivation.adDerivation`.
* `Derivation.basePointsRepresentation_eq_one_of_isCentralPoint`: central points act trivially.
* `TauCeti.HopfAlgebra.IsUnipotentPoint.isNilpotent_adjointRepresentation_sub_one`: over a field,
  `Ad(u) - 1` is nilpotent for a unipotent point `u`.
* `IsSl2Triple.basePointsRepresentation_adjointComodule`: the base-point adjoint action carries
  `sl₂` triples to `sl₂` triples.

## References

* J. S. Milne, *Algebraic Groups* (2017), §10.a and item 10.20.
-/

public section

open scoped TensorProduct
open WithConv

namespace Derivation

open TauCeti

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The representation of base-valued points on the cotangent-dual Lie algebra preserves the Lie
bracket. -/
@[simp]
theorem basePointsRepresentation_adjointComodule_bracket
    (g : WithConv (H →ₐ[R] R))
    (x y : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := adjointComodule (R := R) (H := H)
    Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g ⁅x, y⁆ =
      ⁅Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g x,
        Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g y⁆ := by
  let := adjointComodule (R := R) (H := H)
  let A : CommAlgCat.{max u v} R := CommAlgCat.of R (ULift.{max u v} R)
  let g' : HopfAlgebra.points (H := H) A := AlgHom.mapValue (Algebra.ofId R A) g
  have hbr := endOfPoint_adjointComodule_bracket A g'
    ((1 : A) ⊗ₜ[R] x) ((1 : A) ⊗ₜ[R] y)
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, g',
    Comodule.endOfPoint_mapValue_algebraOfId_tmul] at hbr
  have hproj := congrArg
    ((TensorProduct.lid R (Module.Dual R (Bialgebra.CotangentSpace R H))).toLinearMap.comp
      ((ULift.algEquiv (R := R) (A := R)).toLinearMap.rTensor
        (Module.Dual R (Bialgebra.CotangentSpace R H)))) hbr
  simpa using hproj

/-- **The differential of an inner automorphism is the adjoint action.** On the cotangent-dual Lie
algebra, the differential of conjugation by a base-valued point `g` is the action of `g` in the
adjoint representation. -/
theorem dualCotangentMap_pointConjugationBialgEquiv (g : WithConv (H →ₐ[R] R))
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := adjointComodule (R := R) (H := H)
    dualCotangentMap (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom x =
      Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g x := by
  let _ := adjointComodule (R := R) (H := H)
  apply (cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  have h := tangentScalarExtensionEquiv_adjointComodule_endOfPoint (H := H) (CommAlgCat.of R R) g
    (1 ⊗ₜ[R] x)
  rw [Comodule.endOfPoint_tmul, one_smul,
    Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation] at h
  simp_rw [tangentScalarExtensionEquiv_one_tmul_self] at h
  rw [cotangentLinearEquiv_dualCotangentMap, derivationComp_pointConjugationBialgEquiv,
    mapValue_ofId_eq_pointInCounitAlgebra]
  exact h.symm

/-- The identification of the dual of the cotangent space with the derivations at the identity
carries the adjoint comodule action of a rational point to its adjoint representation. -/
theorem cotangentLinearEquiv_basePointsRepresentation (g : WithConv (H →ₐ[R] R))
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := adjointComodule (R := R) (H := H)
    cotangentLinearEquiv (B := R) (Comodule.basePointsRepresentation (H := H)
        (Module.Dual R (Bialgebra.CotangentSpace R H)) g x) =
      adjointRepresentation R H R g (cotangentLinearEquiv (B := R) x) := by
  let _ := adjointComodule (R := R) (H := H)
  rw [← dualCotangentMap_pointConjugationBialgEquiv, cotangentLinearEquiv_dualCotangentMap,
    derivationComp_pointConjugationBialgEquiv, mapValue_ofId_eq_pointInCounitAlgebra,
    adjointRepresentation_apply]

/-- On the cotangent-dual Lie algebra, a base-valued point acts on a derivation at the identity by
`Derivation.adDerivation`. -/
theorem basePointsRepresentation_cotangentDualLieEquiv_symm (g : WithConv (H →ₐ[R] R))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    letI := adjointComodule (R := R) (H := H)
    Comodule.basePointsRepresentation (H := H) (Module.Dual R (Bialgebra.CotangentSpace R H)) g
        (cotangentDualLieEquiv.symm d) =
      cotangentDualLieEquiv.symm
        (adDerivation R ((Bialgebra.CounitAlgebra.pointsMulEquiv R H R).symm g) d) := by
  let _ := adjointComodule (R := R) (H := H)
  apply (cotangentLinearEquiv (R := R) (A := H) (B := R)).injective
  simp only [cotangentLinearEquiv_basePointsRepresentation, cotangentDualLieEquiv_symm_apply,
    LinearEquiv.apply_symm_apply, adjointRepresentation_apply,
    pointInCounitAlgebra_eq_pointsMulEquiv_symm]

/-- A central base-valued point acts trivially on the cotangent-dual Lie algebra. -/
theorem basePointsRepresentation_eq_one_of_isCentralPoint {g : WithConv (H →ₐ[R] R)}
    (hg : HopfAlgebra.IsCentralPoint g) :
    letI := adjointComodule (R := R) (H := H)
    Comodule.basePointsRepresentation (H := H) (Module.Dual R (Bialgebra.CotangentSpace R H)) g =
      1 := by
  let _ := adjointComodule (R := R) (H := H)
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨d, rfl⟩ : ∃ d, cotangentDualLieEquiv.symm d = x := cotangentDualLieEquiv.symm.surjective x
  rw [basePointsRepresentation_cotangentDualLieEquiv_symm,
    ← pointInCounitAlgebra_eq_pointsMulEquiv_symm, ← mapValue_ofId_eq_pointInCounitAlgebra,
    adDerivation_eq_self_of_isCentralPoint _ (hg.mapValue _), one_apply_eq_self]

/-- **Unipotent points act unipotently in the adjoint representation**: `Ad(u) - 1` is nilpotent for
a unipotent rational point `u` of an affine group over a field with finite-dimensional cotangent
space at the identity. -/
theorem _root_.TauCeti.HopfAlgebra.IsUnipotentPoint.isNilpotent_adjointRepresentation_sub_one
    {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A]
    [Module.Finite k (Bialgebra.CotangentSpace k A)] {u : WithConv (A →ₐ[k] k)}
    (hu : TauCeti.HopfAlgebra.IsUnipotentPoint u) :
    IsNilpotent (adjointRepresentation k A k u - 1) := by
  let _ := adjointComodule (R := k) (H := A)
  let e := cotangentLinearEquiv (R := k) (A := A) (B := k)
  -- `Ad(u)` is the action of `u` on the adjoint comodule, a finite-dimensional representation.
  have hAd : adjointRepresentation k A k u = e.conjRingEquiv
      (Comodule.basePointsRepresentation (Module.Dual k (Bialgebra.CotangentSpace k A)) u) := by
    refine LinearMap.ext fun d ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective d
    simp [e, cotangentLinearEquiv_basePointsRepresentation]
  rw [hAd, ← map_one e.conjRingEquiv, ← map_sub]
  exact (hu.isNilpotent_basePointsRepresentation_sub_one _).map e.conjRingEquiv

/-- Every base-valued point acts on the cotangent-dual Lie algebra by a Lie algebra automorphism. -/
noncomputable def basePointsAdjointLieEquiv (g : WithConv (H →ₐ[R] R)) :
    LieEquiv R (Module.Dual R (Bialgebra.CotangentSpace R H))
      (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
  letI := adjointComodule (R := R) (H := H)
  { toFun := Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g
    invFun := Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g⁻¹
    map_add' := (Comodule.basePointsRepresentation _ g).map_add'
    map_smul' := (Comodule.basePointsRepresentation _ g).map_smul'
    map_lie' := fun {x y} ↦ basePointsRepresentation_adjointComodule_bracket g x y
    left_inv := Representation.inv_self_apply _ g
    right_inv := Representation.self_inv_apply _ g }

/-- `Derivation.basePointsAdjointLieEquiv` acts by `Comodule.basePointsRepresentation` of the
adjoint comodule. -/
@[simp]
theorem basePointsAdjointLieEquiv_apply (g : WithConv (H →ₐ[R] R))
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    letI := adjointComodule (R := R) (H := H)
    basePointsAdjointLieEquiv (R := R) (H := H) g x =
      Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g x := by
  let := adjointComodule (R := R) (H := H)
  rfl

/-- The underlying linear map of `Derivation.basePointsAdjointLieEquiv` is the base-point action of
the adjoint comodule. -/
@[simp]
theorem basePointsAdjointLieEquiv_toLinearMap (g : WithConv (H →ₐ[R] R)) :
    letI := adjointComodule (R := R) (H := H)
    (basePointsAdjointLieEquiv (R := R) (H := H) g).toLinearMap =
      Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g := by
  let := adjointComodule (R := R) (H := H)
  exact LinearMap.ext fun x ↦ basePointsAdjointLieEquiv_apply g x

/-- The identity point acts as the identity Lie automorphism. -/
@[simp]
theorem basePointsAdjointLieEquiv_one :
    basePointsAdjointLieEquiv (R := R) (H := H) 1 = 1 := by
  let := adjointComodule (R := R) (H := H)
  refine LieEquiv.ext fun x ↦ ?_
  simp [one_apply_eq_self]

/-- Convolution multiplication of base-valued points corresponds to composition of their adjoint
Lie automorphisms. -/
@[simp]
theorem basePointsAdjointLieEquiv_mul (g h : WithConv (H →ₐ[R] R)) :
    basePointsAdjointLieEquiv (R := R) (H := H) (g * h) =
      (basePointsAdjointLieEquiv (R := R) (H := H) h).trans
        (basePointsAdjointLieEquiv (R := R) (H := H) g) := by
  let := adjointComodule (R := R) (H := H)
  refine LieEquiv.ext fun x ↦ ?_
  simp [mul_apply_eq_comp]

/-- The inverse of the adjoint Lie automorphism of `g` is the automorphism of `g⁻¹`. -/
@[simp]
theorem basePointsAdjointLieEquiv_symm (g : WithConv (H →ₐ[R] R)) :
    (basePointsAdjointLieEquiv (R := R) (H := H) g).symm =
      basePointsAdjointLieEquiv (R := R) (H := H) g⁻¹ := by
  refine LieEquiv.ext fun x ↦ ?_
  apply (basePointsAdjointLieEquiv (R := R) (H := H) g).symm_apply_eq.mpr
  have h := congrArg
    (fun e : LieEquiv R (Module.Dual R (Bialgebra.CotangentSpace R H))
        (Module.Dual R (Bialgebra.CotangentSpace R H)) => e x)
    (basePointsAdjointLieEquiv_mul (R := R) (H := H) g g⁻¹)
  simpa only [mul_inv_cancel, basePointsAdjointLieEquiv_one, one_apply_eq_self,
    LieEquiv.trans_apply] using h

/-- `Derivation.dualCotangentMap_pointConjugationBialgEquiv` for the categorical isomorphism
`CommHopfAlgCat.innerConjugationIso`. -/
@[simp]
theorem _root_.CommHopfAlgCat.dualCotangentMap_innerConjugationIso (H : _root_.CommHopfAlgCat.{u} R)
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    dualCotangentMap (H.innerConjugationIso g).hom.hom =
      (basePointsAdjointLieEquiv g).toLinearMap := by
  rw [CommHopfAlgCat.innerConjugationIso_hom_hom, basePointsAdjointLieEquiv_toLinearMap]
  exact LinearMap.ext (dualCotangentMap_pointConjugationBialgEquiv g)

end Derivation

namespace CommHopfAlgCat.Hom

open TauCeti

universe u w

/-- Conjugating a homomorphism of affine groups by a base-valued point `g` changes its differential
by the adjoint action of `g`. -/
theorem derivationComp_smul {R : Type u} [CommRing R] {H L : _root_.CommHopfAlgCat.{u} R}
    {B : Type w} [CommRing B] [Algebra R B]
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) (s : H ⟶ L)
    (d : Derivation R L (Bialgebra.CounitAlgebra R L B)) :
    derivationComp (B := B) (g • s).hom d =
      Derivation.adDerivationLieEquiv B
        (AlgHom.mapValue (H := H) (Algebra.ofId R (Bialgebra.CounitAlgebra R H B)) g)
        (derivationComp (B := B) s.hom d) := by
  rw [smul_hom_def, hom_comp, innerConjugationIso_hom_hom, derivationComp_comp,
    LinearMap.comp_apply, derivationComp_pointConjugationBialgEquiv,
    Derivation.adDerivationLieEquiv_apply]

end CommHopfAlgCat.Hom

namespace IsSl2Triple

open TauCeti

universe u v

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- Acting by a base-valued point under the adjoint representation carries an `sl₂` triple in the
tangent Lie algebra to an `sl₂` triple. -/
theorem basePointsRepresentation_adjointComodule
    {h e f : Module.Dual R (Bialgebra.CotangentSpace R H)} (t : IsSl2Triple h e f)
    (g : WithConv (H →ₐ[R] R)) :
    letI := Derivation.adjointComodule (R := R) (H := H)
    IsSl2Triple
      (Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g h)
      (Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g e)
      (Comodule.basePointsRepresentation (Module.Dual R (Bialgebra.CotangentSpace R H)) g f) := by
  let := Derivation.adjointComodule (R := R) (H := H)
  simpa only [Derivation.basePointsAdjointLieEquiv_apply] using
    t.mapLieEquiv (Derivation.basePointsAdjointLieEquiv (R := R) (H := H) g)

end IsSl2Triple
