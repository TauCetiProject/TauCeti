/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# The adjoint action of the normalizer of a closed subgroup on its Lie algebra

Let `G = Spec H` be an affine group over a commutative ring `R`, and let `N` be the closed subgroup
cut out by a Hopf ideal `I`. The rational points `g` of `G` that normalize `N` as a closed subgroup
form the stabilizer of `I` for the conjugation action on Hopf ideals. They act on the Lie algebra
of `N` by the adjoint representation of `G`. On `N` itself such a `g` acts by conjugation, an
automorphism of the coordinate ring `H ⧸ I`, and its differential at the identity is this
action.

If `Lie N` is a finite projective `R`-module, the determinant `LinearMap.projectiveDet` of this
action is a character of the stabilizer with values in the units of `R`. The hypothesis holds if the
cotangent space of `N` at the identity is finite projective, for instance if `R` is a field and `N`
is of finite type.

Over a nonarchimedean local field, if `N` is smooth, its absolute value is the factor by which
conjugation scales Haar measure on the points of `N`; see
`TauCeti.HopfIdeal.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet`.

## Main definitions

* `TauCeti.HopfIdeal.stabilizerAdjointRepresentation`: the action of the stabilizer of `I` on
  `Lie N`.
* `TauCeti.HopfIdeal.stabilizerAdjointDet`: its determinant, as a character with values in `Rˣ`.

## Main results

* `TauCeti.HopfIdeal.adjointRepresentation_apply_mem_lieSubalgebra`: a point normalizing `N`
  preserves `Lie N`.
* `TauCeti.HopfIdeal.projectiveDet_dualCotangentMap_quotientConjugationEquiv`: the determinant of
  the differential of conjugation on `N` is the determinant of the adjoint action on `Lie N`.
* `TauCeti.HopfIdeal.stabilizerAdjointDet_eq_one_of_isUnipotentPoint`: over a field, unipotent
  points act with determinant `1`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §10.
-/

public section

open WithConv

universe u

namespace TauCeti.HopfIdeal

section CommRing

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] (I : HopfIdeal R H)

/-- The differential of conjugation by a rational point is its adjoint action. -/
private theorem adjointRepresentation_apply_eq_derivationComp (g : WithConv (H →ₐ[R] R))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R)) :
    Derivation.adjointRepresentation R H R g d =
      derivationComp (B := R) (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom d := by
  rw [derivationComp_pointConjugationBialgEquiv, Derivation.mapValue_ofId_eq_pointInCounitAlgebra,
    Derivation.adjointRepresentation_apply]

variable {I} in
/-- A rational point that conjugates a closed subgroup into itself preserves its Lie algebra under
the adjoint action. For all points of a normal closed subgroup, with values in any algebra, see
`TauCeti.HopfIdeal.IsNormal.adjointRepresentation_apply_mem_lieSubalgebra`. -/
theorem adjointRepresentation_apply_mem_lieSubalgebra {g : WithConv (H →ₐ[R] R)}
    (hg : I ≤ I.conjugate g) {d : Derivation R H (Bialgebra.CounitAlgebra R H R)}
    (hd : d ∈ I.lieSubalgebra (B := R)) :
    Derivation.adjointRepresentation R H R g d ∈ I.lieSubalgebra (B := R) := by
  rw [mem_lieSubalgebra_iff] at hd ⊢
  intro x hx
  rw [adjointRepresentation_apply_eq_derivationComp, derivationComp_apply]
  refine hd _ ?_
  have := mem_conjugate.mp (hg (mem_toIdeal.mp hx))
  rwa [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom, ← mem_toIdeal] at this

/-- The adjoint action of the rational points normalizing a closed subgroup on its Lie algebra. -/
noncomputable def stabilizerAdjointRepresentation :
    Representation R (MulAction.stabilizer (WithConv (H →ₐ[R] R)) I) (I.lieSubalgebra (B := R)) :=
  Representation.subrepresentation
    ((Derivation.adjointRepresentation R H R).comp (Subgroup.subtype _))
    (I.lieSubalgebra (B := R)).toSubmodule fun g _ hd ↦
      adjointRepresentation_apply_mem_lieSubalgebra
        (g := g) (MulAction.mem_stabilizer_iff.mp g.property).ge hd

@[simp]
theorem coe_stabilizerAdjointRepresentation_apply
    (g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I) (d : I.lieSubalgebra (B := R)) :
    (I.stabilizerAdjointRepresentation g d : Derivation R H (Bialgebra.CounitAlgebra R H R)) =
      Derivation.adjointRepresentation R H R g d :=
  (rfl)

section Det

variable [Module.Finite R (I.lieSubalgebra (B := R))]
  [Module.Projective R (I.lieSubalgebra (B := R))]

/-- The determinant of the adjoint action on the Lie algebra of a closed subgroup, as a character
of the group of rational points normalizing it. The Lie algebra is assumed to be a finite projective
module, and the determinant is `LinearMap.projectiveDet`. -/
noncomputable def stabilizerAdjointDet : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I →* Rˣ :=
  (LinearMap.projectiveDet.comp I.stabilizerAdjointRepresentation).toHomUnits

@[simp]
theorem val_stabilizerAdjointDet_apply (g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I) :
    (I.stabilizerAdjointDet g : R) =
      LinearMap.projectiveDet (I.stabilizerAdjointRepresentation g) :=
  (rfl)

end Det

/-- **The differential of conjugation on a closed subgroup has the determinant of the adjoint
action.** For a rational point `g` normalizing the closed subgroup `N` cut out by `I`, conjugation
by `g` is an automorphism of the coordinate ring `H ⧸ I`, and its differential on the dual of the
cotangent space has the determinant of `Ad(g)` on `Lie N`. The cotangent space is assumed to be
finite projective. -/
theorem projectiveDet_dualCotangentMap_quotientConjugationEquiv
    [Module.Finite R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
    [Module.Projective R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
    (g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I) (hg : I = I.conjugate g) :
    LinearMap.projectiveDet
        (Derivation.dualCotangentMap (I.quotientConjugationEquiv I g hg).toBialgHom) =
      I.stabilizerAdjointDet g := by
  let e : Module.Dual R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal)) ≃ₗ[R]
      I.lieSubalgebra (B := R) :=
    (Derivation.cotangentLinearEquiv (R := R) (A := H ⧸ I.toIdeal) (B := R)).trans
      (I.quotientLieEquiv (B := R)).toLinearEquiv
  rw [val_stabilizerAdjointDet_apply, ← LinearMap.projectiveDet_conj _ e]
  congr 1
  refine LinearMap.ext fun x ↦ Subtype.ext (Derivation.ext fun h ↦ ?_)
  obtain ⟨y, rfl⟩ := e.surjective x
  have he (z) : (e z : Derivation R H (Bialgebra.CounitAlgebra R H R)) =
      I.quotientLieHom (Derivation.cotangentLinearEquiv (B := R) z) :=
    I.quotientLieEquiv_apply_coe _
  have hmk : ((I.quotientConjugationEquiv I g hg).toBialgHom : H ⧸ I.toIdeal →ₐ[R] H ⧸ I.toIdeal)
      (Ideal.Quotient.mkₐ R I.toIdeal h) = Ideal.Quotient.mkₐ R I.toIdeal
        (HopfAlgebra.pointConjugationAlgHom (g : WithConv (H →ₐ[R] R)) h) :=
    I.quotientConjugationEquiv_mk I g hg h
  rw [coe_stabilizerAdjointRepresentation_apply, adjointRepresentation_apply_eq_derivationComp,
    derivationComp_apply, he, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, he,
    Derivation.cotangentLinearEquiv_dualCotangentMap, quotientLieHom_apply_apply,
    quotientLieHom_apply_apply, derivationComp_apply, hmk,
    ← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom]

end CommRing

section Field

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
  (I : HopfIdeal k H)

/-- **Unipotent points act with determinant `1`** on the Lie algebra of a closed subgroup that they
normalize. -/
theorem stabilizerAdjointDet_eq_one_of_isUnipotentPoint
    {g : MulAction.stabilizer (WithConv (H →ₐ[k] k)) I}
    (hg : HopfAlgebra.IsUnipotentPoint (g : WithConv (H →ₐ[k] k))) :
    I.stabilizerAdjointDet g = 1 := by
  let _ := Derivation.adjointComodule (R := k) (H := H)
  let e := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)
  -- The adjoint comodule is a finite-dimensional representation, so `Ad(g) - 1` is nilpotent.
  have hAd : IsNilpotent (Derivation.adjointRepresentation k H k g - 1) := by
    have h := (hg.isNilpotent_basePointsRepresentation_sub_one
      (Module.Dual k (Bialgebra.CotangentSpace k H))).map e.conjRingEquiv
    rw [map_sub, map_one] at h
    convert h using 2
    refine LinearMap.ext fun d ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective d
    simp [e, Derivation.cotangentLinearEquiv_basePointsRepresentation]
  refine Units.ext ?_
  rw [val_stabilizerAdjointDet_apply, LinearMap.projectiveDet_eq_det, Units.val_one]
  refine LinearMap.det_eq_one_of_isNilpotent_sub_one ?_
  exact Module.End.isNilpotent.restrict (p := (I.lieSubalgebra (B := k)).toSubmodule)
    (fun d hd ↦ sub_mem (I.stabilizerAdjointRepresentation g ⟨d, hd⟩).property hd) hAd

end Field

end TauCeti.HopfIdeal
