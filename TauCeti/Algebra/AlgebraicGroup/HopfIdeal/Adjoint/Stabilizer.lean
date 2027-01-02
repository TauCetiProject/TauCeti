/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Determinant.Projective.Operations
import TauCeti.LinearAlgebra.Projection.ProdEquiv
import TauCeti.LinearAlgebra.Determinant.Projective.Semilinear

/-!
# The adjoint action of the normalizer of a closed subgroup on its Lie algebra

Let `G = Spec H` be an affine group over a commutative ring `R`, and let `N` be the closed subgroup
cut out by a Hopf ideal `I`. The rational points `g` of `G` that normalize `N` as a closed subgroup
form the stabilizer of `I` for the conjugation action on Hopf ideals. They act on the Lie algebra
of `N`, with values in any commutative `R`-algebra `B`, by the adjoint representation of `G`. On `N`
itself such a `g` acts by conjugation, an automorphism of the coordinate ring `H ⧸ I`, and its
differential at the identity is this action.

If `Lie N`, with values in `R`, is a finite projective `R`-module, the determinant
`LinearMap.projectiveDet` of this action is a character of the stabilizer with values in the units
of `R`. The hypothesis holds if the cotangent space of `N` at the identity is finite projective, for
instance if `R` is a field and `N` is of finite type.

Over a nonarchimedean local field, if `N` is smooth, its absolute value is the factor by which
conjugation scales Haar measure on the points of `N`; see
`TauCeti.HopfIdeal.conjModulus_eq_normalizedAbsoluteValue_stabilizerAdjointDet`.

## Main definitions

* `TauCeti.HopfIdeal.stabilizerAdjointRepresentation`: the action of the stabilizer of `I` on
  `Lie N`.
* `TauCeti.HopfIdeal.stabilizerAdjointDet`: its determinant, as a character with values in `Rˣ`.

## Main results

* `TauCeti.HopfIdeal.adjointRepresentation_apply_mem_lieSubalgebra_conjugate_iff`: `Ad(g)` carries
  `Lie N` to `Lie gNg⁻¹`.
* `TauCeti.HopfIdeal.adjointRepresentation_apply_mem_lieSubalgebra`: `Ad(g)` maps `Lie N`
  into the Lie algebra of any closed subgroup containing `gNg⁻¹`.
* `TauCeti.HopfIdeal.coe_quotientLieEquiv_derivationComp_quotientConjugationEquiv`: the differential
  of conjugation from `N` to `gNg⁻¹` is the adjoint action of `g`.
* `TauCeti.HopfIdeal.quotientLieEquiv_derivationComp_quotientConjugationEquiv`: the differential of
  conjugation on `N` corresponds to the adjoint action on `Lie N`.
* `TauCeti.HopfIdeal.projectiveDet_dualCotangentMap_quotientConjugationEquiv`: the determinant of
  the differential of conjugation on `N` is the determinant of the adjoint action on `Lie N`.
* `TauCeti.HopfIdeal.projectiveDet_adjointRepresentation_eq_mul_of_isCompl`: the determinant of
  `Ad(g)` is the product of those on `Lie N` and `Lie N'`, if the Lie algebra of the ambient group
  is their direct sum and `g` normalizes both subgroups.
* `TauCeti.HopfIdeal.val_stabilizerAdjointDet_of_eq_comapOfSurjective`: for a normal subgroup `N` of
  a closed subgroup `P`, the determinant at a point of `P` is that of the adjoint action of `P`.
* `TauCeti.HopfIdeal.stabilizerAdjointDet_eq_one_of_isUnipotentPoint`: over a reduced
  ring, if the cotangent space of `N` at the identity is finite projective, unipotent points of `N`
  act with determinant `1`.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §10.
-/

public section

open WithConv

namespace TauCeti.HopfIdeal

variable {R H B : Type*} [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [CommRing B]
  [Algebra R B] (I : HopfIdeal R H)

variable {I} in
/-- `Ad(g)` maps a tangent vector into the Lie algebra of the conjugate `gNg⁻¹` of a closed subgroup
`N` exactly when the vector lies in the Lie algebra of `N`, with values in any algebra. -/
theorem adjointRepresentation_apply_mem_lieSubalgebra_conjugate_iff {g : WithConv (H →ₐ[R] R)}
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    Derivation.adjointRepresentation R H B (AlgHom.mapValue (Algebra.ofId R B) g) d ∈
      (I.conjugate g).lieSubalgebra (B := B) ↔ d ∈ I.lieSubalgebra (B := B) := by
  rw [d.adjointRepresentation_mapValue_ofId_apply, conjugate_eq_comapOfSurjective,
    derivationComp_mem_lieSubalgebra_comapOfSurjective_iff]

variable {I} in
/-- If a rational point `g` conjugates the closed subgroup cut out by `I` into the one cut out by
`J`, then `Ad(g)` maps the Lie algebra of the first into that of the second, with values in any
algebra.
For a normal closed subgroup and points with values in any algebra, see
`TauCeti.HopfIdeal.IsNormal.adjointRepresentation_apply_mem_lieSubalgebra`. -/
theorem adjointRepresentation_apply_mem_lieSubalgebra {J : HopfIdeal R H} {g : WithConv (H →ₐ[R] R)}
    (hg : J ≤ I.conjugate g) {d : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (hd : d ∈ I.lieSubalgebra (B := B)) :
    Derivation.adjointRepresentation R H B (AlgHom.mapValue (Algebra.ofId R B) g) d ∈
      J.lieSubalgebra (B := B) :=
  lieSubalgebra_antitone hg (adjointRepresentation_apply_mem_lieSubalgebra_conjugate_iff.mpr hd)

/-- The adjoint action of the rational points normalizing a closed subgroup on its Lie algebra, with
values in any algebra `B`. -/
noncomputable def stabilizerAdjointRepresentation :
    Representation B (MulAction.stabilizer (WithConv (H →ₐ[R] R)) I) (I.lieSubalgebra (B := B)) :=
  Representation.subrepresentation
    ((Derivation.adjointRepresentation R H B).comp
      ((AlgHom.mapValue (Algebra.ofId R B)).comp (Subgroup.subtype _)))
    (I.lieSubalgebra (B := B)).toSubmodule fun g _ hd ↦
      adjointRepresentation_apply_mem_lieSubalgebra
        (g := g) (mem_stabilizer_iff_conjugate_eq_self.mp g.property).ge hd

@[simp]
theorem coe_stabilizerAdjointRepresentation_apply
    (g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I) (d : I.lieSubalgebra (B := B)) :
    (I.stabilizerAdjointRepresentation g d : Derivation R H (Bialgebra.CounitAlgebra R H B)) =
      Derivation.adjointRepresentation R H B (AlgHom.mapValue (Algebra.ofId R B) g) d :=
  (rfl)

section Det

variable [Module.Finite R (I.lieSubalgebra (B := R))]
  [Module.Projective R (I.lieSubalgebra (B := R))]

/-- The determinant of the adjoint action on the Lie algebra of a closed subgroup, as a character
of the group of rational points normalizing it. The Lie algebra is assumed to be a finite projective
module, and the determinant is `LinearMap.projectiveDet`. -/
noncomputable def stabilizerAdjointDet : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I →* Rˣ :=
  (LinearMap.projectiveDet.comp (I.stabilizerAdjointRepresentation (B := R))).toHomUnits

@[simp]
theorem val_stabilizerAdjointDet_apply (g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I) :
    (I.stabilizerAdjointDet g : R) =
      LinearMap.projectiveDet (I.stabilizerAdjointRepresentation (B := R) g) :=
  (rfl)

end Det

/-- **The adjoint determinant for two subgroups with complementary Lie algebras.** If the Lie
algebra of the ambient group is the direct sum of those of two closed subgroups, and all three are
finite projective, then the determinant of `Ad(g)` for a rational point `g` normalizing both
subgroups is the product of the determinants of its actions on their Lie algebras. -/
theorem projectiveDet_adjointRepresentation_eq_mul_of_isCompl {J : HopfIdeal R H}
    [Module.Finite R (Derivation R H (Bialgebra.CounitAlgebra R H R))]
    [Module.Projective R (Derivation R H (Bialgebra.CounitAlgebra R H R))]
    [Module.Finite R (I.lieSubalgebra (B := R))] [Module.Projective R (I.lieSubalgebra (B := R))]
    [Module.Finite R (J.lieSubalgebra (B := R))] [Module.Projective R (J.lieSubalgebra (B := R))]
    (h : IsCompl (I.lieSubalgebra (B := R)).toSubmodule (J.lieSubalgebra (B := R)).toSubmodule)
    {g : WithConv (H →ₐ[R] R)} (hI : g ∈ MulAction.stabilizer (WithConv (H →ₐ[R] R)) I)
    (hJ : g ∈ MulAction.stabilizer (WithConv (H →ₐ[R] R)) J) :
    LinearMap.projectiveDet (Derivation.adjointRepresentation R H R g) =
      I.stabilizerAdjointDet ⟨g, hI⟩ * J.stabilizerAdjointDet ⟨g, hJ⟩ := by
  have hres {I : HopfIdeal R H} (hg : g ∈ MulAction.stabilizer (WithConv (H →ₐ[R] R)) I)
      (d : I.lieSubalgebra (B := R)) : (I.stabilizerAdjointRepresentation ⟨g, hg⟩ d :
        Derivation R H _) = Derivation.adjointRepresentation R H R g d := by
    simp
  have hp : (I.lieSubalgebra (B := R)).toSubmodule ∈
      Module.End.invtSubmodule (Derivation.adjointRepresentation R H R g) := fun d hd ↦
    Submodule.mem_comap.2 (hres hI ⟨d, hd⟩ ▸ Subtype.property _)
  have hq : (J.lieSubalgebra (B := R)).toSubmodule ∈
      Module.End.invtSubmodule (Derivation.adjointRepresentation R H R g) := fun d hd ↦
    Submodule.mem_comap.2 (hres hJ ⟨d, hd⟩ ▸ Subtype.property _)
  have hfp : (Derivation.adjointRepresentation R H R g).restrict hp =
      I.stabilizerAdjointRepresentation (B := R) ⟨g, hI⟩ :=
    LinearMap.ext fun d ↦ Subtype.ext (hres hI d).symm
  have hfq : (Derivation.adjointRepresentation R H R g).restrict hq =
      J.stabilizerAdjointRepresentation (B := R) ⟨g, hJ⟩ :=
    LinearMap.ext fun d ↦ Subtype.ext (hres hJ d).symm
  have he := Submodule.conj_prodEquivOfIsCompl_prodMap_restrict h hp hq
  rw [LinearEquiv.conj_apply, LinearMap.comp_assoc, hfp, hfq] at he
  rw [val_stabilizerAdjointDet_apply, val_stabilizerAdjointDet_apply,
    ← LinearMap.projectiveDet_prodMap, ← he, LinearMap.projectiveDet_conj]

/-- **The differential of conjugation between closed subgroups is the adjoint action.** Let `N` be
the closed subgroup cut out by `I`, and let `J` cut out `gNg⁻¹` for a rational point `g`. The
differential of conjugation by `g` from `N` to `gNg⁻¹` is `Ad(g)` on the tangent vectors of the
ambient group, with values in any algebra. No finiteness is assumed. -/
theorem coe_quotientLieEquiv_derivationComp_quotientConjugationEquiv (J : HopfIdeal R H)
    (g : WithConv (H →ₐ[R] R)) (hJ : J = I.conjugate g)
    (d : Derivation R (H ⧸ I.toIdeal) (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B)) :
    (J.quotientLieEquiv (derivationComp (B := B) (I.quotientConjugationEquiv J g hJ).toBialgHom d) :
        Derivation R H (Bialgebra.CounitAlgebra R H B)) =
      Derivation.adjointRepresentation R H B (AlgHom.mapValue (Algebra.ofId R B) g)
        (I.quotientLieEquiv d) := by
  have h := congrArg (fun f ↦ derivationComp (B := B) f d)
    (I.quotientConjugationEquiv_toBialgHom_comp_mkBialgHom J g hJ)
  simp only [derivationComp_comp, LinearMap.comp_apply] at h
  simpa only [quotientLieEquiv_apply_coe, quotientLieHom_apply,
    Derivation.adjointRepresentation_mapValue_ofId_apply] using h

/-- **The differential of conjugation on a closed subgroup is the adjoint action.** For a rational
point `g` normalizing the closed subgroup `N` cut out by `I`, the differential of conjugation by `g`
on `N` corresponds to `Ad(g)` under the identification of the tangent vectors of `N` with `Lie N`,
with values in any algebra. No finiteness is assumed. -/
theorem quotientLieEquiv_derivationComp_quotientConjugationEquiv
    (g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I)
    (d : Derivation R (H ⧸ I.toIdeal) (Bialgebra.CounitAlgebra R (H ⧸ I.toIdeal) B)) :
    I.quotientLieEquiv (derivationComp (B := B) (I.quotientConjugationEquiv I g
        (mem_stabilizer_iff_conjugate_eq_self.mp g.property).symm).toBialgHom d) =
      I.stabilizerAdjointRepresentation g (I.quotientLieEquiv d) :=
  Subtype.ext <| (I.coe_quotientLieEquiv_derivationComp_quotientConjugationEquiv I g _ d).trans
    (I.coe_stabilizerAdjointRepresentation_apply g _).symm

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
        (mem_stabilizer_iff_conjugate_eq_self.mp g.property).symm).toBialgHom) =
      I.stabilizerAdjointDet g := by
  rw [val_stabilizerAdjointDet_apply]
  refine (LinearMap.projectiveDet_eq_map_of_comp_eq (σ := RingHom.id R)
    ((Derivation.cotangentLinearEquiv (R := R) (A := H ⧸ I.toIdeal) (B := R)).trans
      (I.quotientLieEquiv (B := R)).toLinearEquiv) _ _ fun x ↦ ?_).symm
  simp only [LinearEquiv.trans_apply, LieEquiv.coe_toLinearEquiv,
    Derivation.cotangentLinearEquiv_dualCotangentMap,
    quotientLieEquiv_derivationComp_quotientConjugationEquiv]

/-- **The adjoint determinant does not depend on the ambient group.** Let `P → G` be a closed
immersion of affine groups, given by the surjective coordinate map `f`, and let `N` be a normal
closed subgroup of `P`. A rational point `x` of `P` normalizes `N` as a closed subgroup of `G`, and
the determinant of its action on `Lie N` through the adjoint representation of `G` is the one
through the adjoint representation of `P`. -/
theorem val_stabilizerAdjointDet_of_eq_comapOfSurjective {K : Type*} [CommRing K]
    [_root_.HopfAlgebra R K] {J : HopfIdeal R H} {N : HopfIdeal R K} (hN : N.IsNormal)
    (f : H →ₐc[R] K) (hf : Function.Surjective f) (hJ : J = N.comapOfSurjective f hf)
    [Module.Finite R (N.lieSubalgebra (B := R))] [Module.Projective R (N.lieSubalgebra (B := R))]
    [Module.Finite R (J.lieSubalgebra (B := R))] [Module.Projective R (J.lieSubalgebra (B := R))]
    (x : WithConv (K →ₐ[R] R)) {g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) J}
    (hg : BialgHom.mapDomain f x = g) :
    (J.stabilizerAdjointDet g : R) =
      LinearMap.projectiveDet (hN.adjointRepresentation R x) := by
  subst hJ
  -- The differential of the closed immersion identifies the two Lie algebras of `N`.
  let e : N.lieSubalgebra (B := R) ≃ₗ[R] (N.comapOfSurjective f hf).lieSubalgebra (B := R) :=
    ((LieSubalgebra.equivMapOfInjective (derivationCompLieHom (B := R) f)
        (N.lieSubalgebra (B := R)) (derivationCompLieHom_injective_of_surjective f hf)).trans
      (LieEquiv.ofEq _ _ (congrArg SetLike.coe
        (N.lieSubalgebra_comapOfSurjective f hf).symm))).toLinearEquiv
  have he (d) : (e d : Derivation R H (Bialgebra.CounitAlgebra R H R)) =
      derivationComp (B := R) f d := by
    rw [LieEquiv.coe_toLinearEquiv, LieEquiv.trans_apply, LieEquiv.ofEq_apply]
    exact (LieSubalgebra.equivMapOfInjective_toFun_coe _ _ _ d).trans
      (derivationCompLieHom_apply f _)
  rw [val_stabilizerAdjointDet_apply]
  refine LinearMap.projectiveDet_eq_map_of_comp_eq (σ := RingHom.id R) e _ _ fun d ↦
    Subtype.ext ?_
  rw [coe_stabilizerAdjointRepresentation_apply, he, he, hN.coe_adjointRepresentation_apply,
    Derivation.derivationComp_adjointRepresentation, hg, Algebra.ofId_self, AlgHom.mapValue_id,
    MonoidHom.id_apply]

/-- **Unipotent points of a closed subgroup act with determinant `1`** on its Lie algebra, over a
reduced ring, if its cotangent space at the identity is finite projective. The point `g` of the
ambient group is the image of a unipotent point `x` of the closed subgroup. Over `k[ε]` with
`ε ^ 2 = 0` the point `1 + ε` of `𝔾ₘ` is a unipotent point of `N = 𝔾ₘ ⋉ 𝔾ₐ`, and it acts on
`Lie N` with determinant `1 + ε`. -/
theorem stabilizerAdjointDet_eq_one_of_isUnipotentPoint
    [IsReduced R] [Module.Finite R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
    [Module.Projective R (Bialgebra.CotangentSpace R (H ⧸ I.toIdeal))]
    {g : MulAction.stabilizer (WithConv (H →ₐ[R] R)) I} {x : WithConv (H ⧸ I.toIdeal →ₐ[R] R)}
    (hg : BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom I.toIdeal) x = g)
    (hx : HopfAlgebra.IsUnipotentPoint x) : I.stabilizerAdjointDet g = 1 := by
  let e := (I.quotientLieEquiv (B := R)).toLinearEquiv
  have he (d) : (e d : Derivation R H (Bialgebra.CounitAlgebra R H R)) =
      derivationComp (B := R) (Bialgebra.Quotient.mkBialgHom I.toIdeal) d :=
    (I.quotientLieEquiv_apply_coe d).trans (I.quotientLieHom_apply d)
  -- `Ad(g)` on `Lie N` corresponds to the adjoint action of `x` for the group `N` itself.
  have hAd : I.stabilizerAdjointRepresentation (B := R) g =
      e.conjRingEquiv (Derivation.adjointRepresentation R (H ⧸ I.toIdeal) R x) := by
    refine (e.eq_conjRingEquiv_apply_iff _).mpr (LinearMap.ext fun d ↦ Subtype.ext ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      coe_stabilizerAdjointRepresentation_apply, Algebra.ofId_self, AlgHom.mapValue_id,
      MonoidHom.id_apply, ← hg, he, Derivation.derivationComp_adjointRepresentation]
  refine Units.ext ?_
  rw [val_stabilizerAdjointDet_apply, Units.val_one]
  refine LinearMap.projectiveDet_eq_one_of_isNilpotent_sub_one ?_
  rw [hAd, ← map_one e.conjRingEquiv, ← map_sub]
  exact hx.isNilpotent_adjointRepresentation_sub_one.map e.conjRingEquiv

end TauCeti.HopfIdeal
