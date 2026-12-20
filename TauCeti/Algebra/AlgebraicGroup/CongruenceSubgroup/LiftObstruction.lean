/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
public import TauCeti.GroupTheory.GroupExtension.LiftObstruction
public import TauCeti.GroupTheory.GroupExtension.Quotient.Action

/-!
# The obstruction to lifting a homomorphism along a square-zero ideal

Let `G = Spec H` be an affine group over a commutative ring `k`, let `R` be a commutative
`k`-algebra and let `I` be an ideal of `R` with `I * I = ⊥`. The kernel `K` of `G(R) → G(R ⧸ I)` is
abelian: it is the group of `k`-linear maps from the cotangent space of `G` at the identity to `I`.
So `G(R) ⧸ K` acts on `K` by conjugation. If `G` is formally smooth, then `G(R) ⧸ K = G(R ⧸ I)`.
A homomorphism `φ : Γ →* G(R ⧸ I)` from an abstract group then makes `K` a `Γ`-module, and it has an
obstruction class in `H²(Γ, K)` that vanishes exactly when `φ` lifts to `G(R)`.

The class is `GroupExtension.liftObstruction` for the extension of `G(R) ⧸ K` by `K`. The kernel `K`
is not central in general, so the action of `Γ` on `K` is not trivial.

## Main definitions

* `TauCeti.HopfAlgebra.squareZeroObstruction`: the class in `H²(Γ, K)` of `φ : Γ →* G(R ⧸ I)`.

## Main results

* `TauCeti.HopfAlgebra.conjugationActionOf_toQuotientCongruenceSubgroup_smul`: `γ` acts on `K` by
  conjugation with each point of `G(R)` over `φ γ`.
* `TauCeti.HopfAlgebra.squareZeroObstruction_eq_zero_iff`: the class vanishes exactly when `φ`
  lifts to `G(R)`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.2.
* K. S. Brown, *Cohomology of Groups*, Springer, 1982, §IV.3.
-/

public section

open groupCohomology WithConv
open scoped IsMulCommutative

namespace TauCeti.HopfAlgebra

variable {k : Type*} {H R Γ : Type} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] [Group Γ] (I : Ideal R) [IsMulCommutative (congruenceSubgroup k H I)]
  (hlift : Function.Surjective ((Ideal.Quotient.mkₐ k I).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ I))
  (φ : Γ →* WithConv (H →ₐ[k] R ⧸ I))

/-- A homomorphism `φ : Γ →* G(R ⧸ I)`, read in `G(R) ⧸ K` for the kernel `K` of reduction. -/
noncomputable def toQuotientCongruenceSubgroup :
    Γ →* WithConv (H →ₐ[k] R) ⧸ congruenceSubgroup k H I :=
  (quotientCongruenceSubgroupEquiv k H I hlift).symm.toMonoidHom.comp φ

omit [IsMulCommutative (congruenceSubgroup k H I)] in
@[simp]
theorem quotientCongruenceSubgroupEquiv_toQuotientCongruenceSubgroup (γ : Γ) :
    quotientCongruenceSubgroupEquiv k H I hlift (toQuotientCongruenceSubgroup I hlift φ γ) = φ γ :=
  (quotientCongruenceSubgroupEquiv k H I hlift).apply_symm_apply _

omit [IsMulCommutative (congruenceSubgroup k H I)] in
/-- The class of a point `x` of `G(R)` is the value at `γ` exactly when `x` lies over `φ γ`. -/
theorem toQuotientCongruenceSubgroup_eq_mk_iff {γ : Γ} {x : WithConv (H →ₐ[k] R)} :
    toQuotientCongruenceSubgroup I hlift φ γ = x ↔
      AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x = φ γ := by
  rw [← (quotientCongruenceSubgroupEquiv k H I hlift).injective.eq_iff,
    quotientCongruenceSubgroupEquiv_toQuotientCongruenceSubgroup,
    quotientCongruenceSubgroupEquiv_mk, eq_comm]

/-- If the point `x` of `G(R)` lies over `φ γ`, then `γ` acts on the kernel `K` of reduction by
conjugation with `x`. -/
theorem conjugationActionOf_toQuotientCongruenceSubgroup_smul {γ : Γ} {x : WithConv (H →ₐ[k] R)}
    (h : AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x = φ γ) (n : congruenceSubgroup k H I) :
    letI := (congruenceSubgroup k H I).conjugationActionOf (toQuotientCongruenceSubgroup I hlift φ)
    γ • n = MulAut.conjNormal x n :=
  Subgroup.conjugationActionOf_smul _ _ ((toQuotientCongruenceSubgroup_eq_mk_iff I hlift φ).2 h) n

/-- **The obstruction to lifting `φ : Γ →* G(R ⧸ I)` to `G(R)`**: a class in `H²(Γ, K)`, where the
kernel `K` of `G(R) → G(R ⧸ I)` is abelian and `Γ` acts on it through `φ` and conjugation. The
kernel is abelian when `I * I = ⊥`, by
`TauCeti.HopfAlgebra.isMulCommutative_congruenceSubgroup`. The points of `G(R ⧸ I)` lift to `G(R)`
when `G` is formally smooth and `I` is nilpotent. -/
noncomputable def squareZeroObstruction :
    letI := (congruenceSubgroup k H I).conjugationActionOf (toQuotientCongruenceSubgroup I hlift φ)
    H2 (Rep.ofMulDistribMulAction Γ (congruenceSubgroup k H I)) :=
  letI := (congruenceSubgroup k H I).quotientConjugationAction
  letI := (congruenceSubgroup k H I).conjugationActionOf (toQuotientCongruenceSubgroup I hlift φ)
  (congruenceSubgroup k H I).quotientExtension.liftObstruction
    (toQuotientCongruenceSubgroup I hlift φ)
    ((congruenceSubgroup k H I).quotientExtension_inducesAction.pullback _)

/-- **The obstruction vanishes exactly when `φ` lifts to `G(R)`.** -/
theorem squareZeroObstruction_eq_zero_iff :
    squareZeroObstruction I hlift φ = 0 ↔
      ∃ ψ : Γ →* WithConv (H →ₐ[k] R), (AlgHom.mapValue (Ideal.Quotient.mkₐ k I)).comp ψ = φ := by
  let := (congruenceSubgroup k H I).conjugationActionOf (toQuotientCongruenceSubgroup I hlift φ)
  rw [squareZeroObstruction, GroupExtension.liftObstruction_eq_zero_iff,
    Subgroup.quotientExtension_rightHom]
  refine exists_congr fun ψ ↦ ?_
  rw [MonoidHom.ext_iff, MonoidHom.ext_iff]
  refine forall_congr' fun γ ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply, eq_comm,
    toQuotientCongruenceSubgroup_eq_mk_iff]

end TauCeti.HopfAlgebra
