/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Determinant.Projective.Semilinear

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
* `TauCeti.HopfIdeal.quotientLieEquiv_derivationComp_quotientConjugationEquiv`: the differential of
  conjugation on `N` corresponds to the adjoint action on `Lie N`.
* `TauCeti.HopfIdeal.projectiveDet_dualCotangentMap_quotientConjugationEquiv`: the determinant of
  the differential of conjugation on `N` is the determinant of the adjoint action on `Lie N`.
* `TauCeti.HopfIdeal.stabilizerAdjointDet_eq_one_of_isUnipotentPoint`: over a field, if the
  cotangent space of `N` at the identity is finite-dimensional, unipotent points of `N` act with
  determinant `1`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §10.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

section CommRing

variable {R H : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] (I : HopfIdeal R H)

variable {I} in
/-- A rational point that conjugates a closed subgroup into itself preserves its Lie algebra under
the adjoint action. For all points of a normal closed subgroup, with values in any algebra, see
`TauCeti.HopfIdeal.IsNormal.adjointRepresentation_apply_mem_lieSubalgebra`. -/
theorem adjointRepresentation_apply_mem_lieSubalgebra {g : WithConv (H →ₐ[R] R)}
    (hg : I ≤ I.conjugate g) {d : Derivation R H (Bialgebra.CounitAlgebra R H R)}
    (hd : d ∈ I.lieSubalgebra (B := R)) :
    Derivation.adjointRepresentation R H R g d ∈ I.lieSubalgebra (B := R) := by
  rw [Derivation.adjointRepresentation_apply_eq_derivationComp]
  refine lieSubalgebra_antitone hg ?_
  rwa [conjugate_eq_comapOfSurjective, derivationComp_mem_lieSubalgebra_comapOfSurjective_iff]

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

/-- **The differential of conjugation on a closed subgroup is the adjoint action.** For a rational
point `g` normalizing the closed subgroup `N` cut out by `I`, the differential of conjugation by `g`
on `N` corresponds to `Ad(g)` under the identification of the tangent vectors of `N` with `Lie N`.
No finiteness is assumed. -/
theorem quotientLieEquiv_derivationComp_quotientConjugationEquiv
    (g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I)
    (d : Derivation R (H ⧸ I.toIdeal) (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) R)) :
    I.quotientLieEquiv (derivationComp (B := R) (I.quotientConjugationEquiv I g
        (MulAction.mem_stabilizer_iff.mp g.property).symm).toBialgHom d) =
      I.stabilizerAdjointRepresentation g (I.quotientLieEquiv d) := by
  have hcomp : (I.quotientConjugationEquiv I g
        (MulAction.mem_stabilizer_iff.mp g.property).symm).toBialgHom.comp
          (Bialgebra.Quotient.mkBialgHom I.toIdeal) =
      (Bialgebra.Quotient.mkBialgHom I.toIdeal).comp
        (HopfAlgebra.pointConjugationBialgEquiv (g : WithConv (H →ₐ[R] R))).toBialgHom := by
    ext x
    have hx : HopfAlgebra.pointConjugationBialgEquiv (g : WithConv (H →ₐ[R] R)) x =
        HopfAlgebra.pointConjugationAlgHom (g : WithConv (H →ₐ[R] R)) x :=
      DFunLike.congr_fun (HopfAlgebra.pointConjugationBialgEquiv_toAlgHom _) x
    simp [hx]
  refine Subtype.ext ?_
  rw [coe_stabilizerAdjointRepresentation_apply,
    Derivation.adjointRepresentation_apply_eq_derivationComp]
  simp only [quotientLieEquiv_apply_coe, quotientLieHom_apply]
  rw [← LinearMap.comp_apply, ← derivationComp_comp, hcomp, derivationComp_comp,
    LinearMap.comp_apply]

/-- **The differential of conjugation on a closed subgroup has the determinant of the adjoint
action.** For a rational point `g` normalizing the closed subgroup `N` cut out by `I`, conjugation
by `g` is an automorphism of the coordinate ring `H ⧸ I`, and its differential on the dual of the
cotangent space has the determinant of `Ad(g)` on `Lie N`. This dual and `Lie N`, which are
isomorphic, are assumed to be finite projective. -/
theorem projectiveDet_dualCotangentMap_quotientConjugationEquiv
    [Module.Finite R (Module.Dual R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal)))]
    [Module.Projective R (Module.Dual R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal)))]
    [Module.Finite R (I.lieSubalgebra (B := R))] [Module.Projective R (I.lieSubalgebra (B := R))]
    (g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I) :
    LinearMap.projectiveDet (Derivation.dualCotangentMap (I.quotientConjugationEquiv I g
        (MulAction.mem_stabilizer_iff.mp g.property).symm).toBialgHom) =
      I.stabilizerAdjointDet g := by
  rw [val_stabilizerAdjointDet_apply]
  refine (LinearMap.projectiveDet_eq_map_of_comp_eq (σ := RingHom.id R)
    ((Derivation.cotangentLinearEquiv (R := R) (A := H ⧸ I.toIdeal) (B := R)).trans
      (I.quotientLieEquiv (B := R)).toLinearEquiv) _ _ fun x ↦ ?_).symm
  simp only [LinearEquiv.trans_apply, LieEquiv.coe_toLinearEquiv,
    Derivation.cotangentLinearEquiv_dualCotangentMap,
    quotientLieEquiv_derivationComp_quotientConjugationEquiv]

end CommRing

section Field

variable {k H : Type*} [Field k] [CommRing H] [_root_.HopfAlgebra k H] (I : HopfIdeal k H)
  [Module.Finite k (Bialgebra.CotangentSpace k (H ⧸ I.toIdeal))]

/-- **Unipotent points of a closed subgroup act with determinant `1`** on its Lie algebra, if its
cotangent space at the identity is finite-dimensional. The point `g` of the ambient group is the
image of a unipotent point `x` of the closed subgroup. -/
theorem stabilizerAdjointDet_eq_one_of_isUnipotentPoint
    {g : MulAction.stabilizer (WithConv (H →ₐ[k] k)) I} {x : WithConv (H ⧸ I.toIdeal →ₐ[k] k)}
    (hg : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) x = g)
    (hx : HopfAlgebra.IsUnipotentPoint x) : I.stabilizerAdjointDet g = 1 := by
  let e := (I.quotientLieEquiv (B := k)).toLinearEquiv
  have he (d) : (e d : Derivation k H (Bialgebra.CounitAlgebra k H k)) =
      derivationComp (B := k) (Bialgebra.Quotient.mkBialgHom I.toIdeal) d :=
    (I.quotientLieEquiv_apply_coe d).trans (I.quotientLieHom_apply d)
  -- `Ad(g)` on `Lie N` corresponds to the adjoint action of `x` for the group `N` itself.
  have hAd : I.stabilizerAdjointRepresentation g =
      e.toLinearMap ∘ₗ Derivation.adjointRepresentation k (H ⧸ I.toIdeal) k x ∘ₗ
        e.symm.toLinearMap := by
    refine LinearMap.ext fun d ↦ ?_
    obtain ⟨d, rfl⟩ := e.surjective d
    refine Subtype.ext ?_
    simp only [coe_stabilizerAdjointRepresentation_apply, ← hg, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, he,
      Derivation.derivationComp_adjointRepresentation]
  refine Units.ext ?_
  rw [val_stabilizerAdjointDet_apply, LinearMap.projectiveDet_eq_det, hAd, LinearMap.det_conj,
    Units.val_one]
  exact LinearMap.det_eq_one_of_isNilpotent_sub_one hx.isNilpotent_adjointRepresentation_sub_one

end Field

end TauCeti.HopfIdeal
