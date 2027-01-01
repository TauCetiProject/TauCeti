/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Basic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.PointTopology.HopfIdeal
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.IndexRatio
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Modulus

/-!
# The modular character of a smooth affine group over a local field

Let `E` be a nonarchimedean local field of any characteristic, and let `G = Spec H` be an affine
group over a commutative ring `k` with a homomorphism to `E`, for instance `k = E`, whose base
change to `E` is smooth. The group of points `G(E) = WithConv (H →ₐ[k] E)` is locally compact, and
its modular character is the adjoint modulus

`Δ(g) = |det Ad(g)|_E`

(`TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`). In other words the image of a left
Haar measure `μ` under right translation by `g` is `|det Ad(g)|_E • μ`. This is the convention of
`MeasureTheory.Measure.modularCharacter`; some authors call the inverse of `Δ` the modulus.

The proof applies the theorem `BialgEquiv.modulus_mapDomainContinuousMulEquiv`, on the modulus of an
algebraic automorphism of a smooth affine group over `E`, to conjugation by `g`. That theorem is
about groups over `E`; here `G` may be defined over a subring.

Smoothness cannot be dropped in characteristic `p`: for `G = αₚ ⋊ 𝔾ₘ`, with `𝔾ₘ` acting on `αₚ` by
scaling, `G(E) = Eˣ` is commutative, but `|det Ad(t)|_E = |t|_E`.

## Main results

* `TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`: the modular character of `G(E)`.
* `TauCeti.LocalIntegration.map_right_mul_eq_adjointModulus_smul`: right translation of a left Haar
  measure.
* `TauCeti.LocalIntegration.isMulRightInvariant_iff_adjointModulus_eq_one`: `G(E)` is unimodular
  exactly when the adjoint modulus is trivial.
* `TauCeti.LocalIntegration.isMulRightInvariant_of_subsingleton_groupLike`: `G(E)` is unimodular if
  the cotangent space of `G` at the identity is free, as it is when `k` is a field, and `G` has no
  nontrivial characters over `k`.
* `TauCeti.HopfIdeal.IsNormal.modularCharacter_eq_normalizedAbsoluteValue_stabilizerAdjointDet`: for
  a smooth closed subgroup `B` with a normal subgroup `N`, the modular character of `B(E)` is
  `|det (Ad b | Lie N)|` wherever this is the adjoint modulus of `B`.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, Theorem 3.71, p. 196, and the calculation of the modulus of an automorphism on
  p. 197. The source assumes characteristic zero, which is not needed here.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5, p. 16.
-/

public section

open MeasureTheory TauCeti.PointTopology WithConv
open scoped NNReal TauCeti.PointTopology TensorProduct

universe u

namespace TauCeti.LocalIntegration

/-- `modularCharacter_eq_adjointModulus` for a group over the local field itself. -/
private theorem modularCharacter_eq_adjointModulus_self {E H : Type u} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
    [Algebra.Smooth E H] (g : WithConv (H →ₐ[E] E)) :
    Measure.modularCharacter g = adjointModulus E H E g := by
  borelize (WithConv (H →ₐ[E] E))
  have hconj : (HopfAlgebra.pointConjugationBialgEquiv g).mapDomainContinuousMulEquiv (R := E) =
      ContinuousAut.conj g := ContinuousMulEquiv.ext fun x ↦ by
    rw [BialgEquiv.mapDomainContinuousMulEquiv_apply,
      HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self, ContinuousAut.conj_apply]
  -- The modular character at `g` is the factor by which conjugation by `g` scales Haar measure.
  rw [adjointModulus_apply, ← Derivation.det_dualCotangentMap_pointConjugationBialgEquiv,
    ← BialgEquiv.modulus_mapDomainContinuousMulEquiv, hconj, ← mulEquivHaarChar_conj,
    mulEquivHaarChar_eq_modulus]

variable {k : Type*} {H E : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [Field E] [Algebra k E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra.Smooth E (E ⊗[k] H)]

/-- **The modular character of a smooth affine group over a local field** is the normalized absolute
value of the determinant of the adjoint action: `Δ(g) = |det Ad(g)|_E`. The group may be defined
over any ring `k` with a homomorphism to `E`, and only its base change to `E` has to be smooth. The
group of points is then locally compact, because this base change is of finite type. -/
theorem modularCharacter_eq_adjointModulus (g : WithConv (H →ₐ[k] E)) :
    Measure.modularCharacter g = adjointModulus k H E g := by
  rw [← adjointModulus_baseChangePointsMulEquiv, ← modularCharacter_eq_adjointModulus_self,
    ← PointTopology.baseChangePointsContinuousMulEquiv_apply,
    ContinuousMulEquiv.modularCharacter_apply]

section Measure

variable [MeasurableSpace (WithConv (H →ₐ[k] E))] [BorelSpace (WithConv (H →ₐ[k] E))]
  (μ : Measure (WithConv (H →ₐ[k] E))) [μ.IsHaarMeasure]

/-- **Right translation of a left Haar measure** on the points of a smooth affine group over a local
field: the image of `μ` under `x ↦ x * g` is `|det Ad(g)|_E • μ`. -/
theorem map_right_mul_eq_adjointModulus_smul (g : WithConv (H →ₐ[k] E)) :
    μ.map (· * g) = adjointModulus k H E g • μ := by
  rw [Measure.map_right_mul_eq_modularCharacter_smul_of_sigmaCompactSpace,
    modularCharacter_eq_adjointModulus]

/-- **Unimodularity.** A left Haar measure on the points of a smooth affine group over a local field
is right invariant if and only if the adjoint modulus is trivial. -/
theorem isMulRightInvariant_iff_adjointModulus_eq_one :
    μ.IsMulRightInvariant ↔ adjointModulus k H E = 1 := by
  rw [← Measure.modularCharacter_eq_one_iff_isMulRightInvariant μ, MonoidHom.ext_iff,
    MonoidHom.ext_iff]
  exact forall_congr' fun g ↦ by rw [← modularCharacter_eq_adjointModulus]

/-- **Unimodularity of a group without characters.** If the cotangent space of a smooth affine group
at the identity is free, as it is when `k` is a field, and the group has no nontrivial characters
over `k`, then left Haar measures on its points over a local field are right invariant. -/
theorem isMulRightInvariant_of_subsingleton_groupLike
    [Module.Free k (Bialgebra.CotangentSpace k H)] [Subsingleton (GroupLike k H)] :
    μ.IsMulRightInvariant :=
  (isMulRightInvariant_iff_adjointModulus_eq_one μ).2
    (adjointModulus_eq_one_of_subsingleton_groupLike k H E)

end Measure

end TauCeti.LocalIntegration

/-- **The modular character computed on a normal subgroup.** Let `B` be a smooth closed subgroup of
an affine group of finite type over a nonarchimedean local field `F`, and `N` a normal closed
subgroup of `B`. If the adjoint action of a rational point `b` of `B` on `Lie B` and on `Lie N` has
determinants of the same absolute value, then the modular character of `B(F)` at `b` is
`|det (Ad b | Lie N)|`. Here `J` cuts out `N` as a closed subgroup of the ambient group. -/
theorem TauCeti.HopfIdeal.IsNormal.modularCharacter_eq_normalizedAbsoluteValue_stabilizerAdjointDet
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : FiniteTypeCommHopfAlgCat.{u, u} F} {B J : HopfIdeal F G}
    [Algebra.Smooth F (FiniteTypeCommHopfAlgCat.quotient G B)]
    {N : HopfIdeal F (FiniteTypeCommHopfAlgCat.quotient G B)} (hN : N.IsNormal)
    (hJ : J = N.comapOfSurjective (CommHopfAlgCat.mkQuotient G.obj B).hom
      (CommHopfAlgCat.mkQuotient_surjective _ _))
    {b : CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F)}
    (hb : (b : WithConv (G →ₐ[F] F)) ∈ MulAction.stabilizer (WithConv (G →ₐ[F] F)) J)
    (hmod : ∀ x : WithConv (FiniteTypeCommHopfAlgCat.quotient G B →ₐ[F] F),
      BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj B).hom x = b →
        LocalIntegration.adjointModulus F _ F x =
          (normalizedAbsoluteValue F (LinearMap.det (hN.adjointRepresentation F x)) : ℝ≥0)) :
    Measure.modularCharacter b =
      (normalizedAbsoluteValue F (J.stabilizerAdjointDet ⟨b, hb⟩ : Fˣ) : ℝ≥0) := by
  obtain ⟨x, rfl⟩ := (quotientPointsSubgroupContinuousMulEquiv F G.obj B).surjective b
  have hx : BialgHom.mapDomain (CommHopfAlgCat.mkQuotient G.obj B).hom x =
      quotientPointsSubgroupContinuousMulEquiv F G.obj B x := by
    rw [coe_quotientPointsSubgroupContinuousMulEquiv_apply, CommHopfAlgCat.coe_quotientPointsHom]
  rw [ContinuousMulEquiv.modularCharacter_apply,
    LocalIntegration.modularCharacter_eq_adjointModulus, hmod x hx,
    HopfIdeal.val_stabilizerAdjointDet_of_eq_comapOfSurjective hN _ _ hJ x hx,
    LinearMap.projectiveDet_eq_det]
