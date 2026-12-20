/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Quotient
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.GroupTheory.GroupExtension.Quotient.Action

/-!
# The obstruction to lifting a homomorphism along a square-zero ideal

Let `G = Spec H` be an affine group over a commutative ring `k`, let `R` be a commutative
`k`-algebra and let `I` be an ideal of `R` with `I * I = ⊥`. The kernel `K` of `G(R) → G(R ⧸ I)` is
abelian: it is the group of `k`-linear maps from the cotangent space of `G` at the identity to `I`.
So `G(R) ⧸ K` acts on `K` by conjugation. If `G` is formally smooth, then `G(R) ⧸ K = G(R ⧸ I)`.
A homomorphism `φ : Γ →* G(R ⧸ I)` from an abstract group then makes `K` a `Γ`-module, and it has an
obstruction class in `H²(Γ, K)` that vanishes exactly when `φ` lifts to `G(R)`.

The first part treats an abelian normal subgroup `N` of any group `E` and a homomorphism
`q : Γ →* E ⧸ N`. The class is that of the pullback of `1 → N → E → E ⧸ N → 1` along `q`.
`GroupExtension.liftObstruction` is the case of a central kernel, where `Γ` acts trivially. The
kernel of `G(R) → G(R ⧸ I)` is not central in general.

## Main definitions

* `Subgroup.liftObstruction N q`: the class in `H²(Γ, N)` of a homomorphism `q : Γ →* E ⧸ N`.
* `TauCeti.HopfAlgebra.squareZeroObstruction`: the class in `H²(Γ, K)` of `φ : Γ →* G(R ⧸ I)`.

## Main results

* `Subgroup.liftObstruction_eq_zero_iff`: the class vanishes exactly when `q` lifts to `E`.
* `TauCeti.HopfAlgebra.bijective_congruenceCotangentHom_bot`: the points of `K` are the linear maps
  from the cotangent space to `I`.
* `TauCeti.HopfAlgebra.squareZeroObstruction_eq_zero_iff`: the class vanishes exactly when `φ`
  lifts to `G(R)`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.2.
* K. S. Brown, *Cohomology of Groups*, Springer, 1982, §IV.3.
-/

public section

open groupCohomology WithConv
open scoped IsMulCommutative

namespace Subgroup

variable {E Γ : Type*} [Group E] [Group Γ] (N : Subgroup E) [N.Normal] [IsMulCommutative N]

/-- The action of `Γ` on an abelian normal subgroup `N` of `E` through `q : Γ →* E ⧸ N` and
conjugation. Use `letI := N.conjugationActionOf q` to install it locally. -/
@[instance_reducible]
def conjugationActionOf (q : Γ →* E ⧸ N) : MulDistribMulAction Γ N :=
  letI := N.quotientConjugationAction
  MulDistribMulAction.compHom N q

/-- If `e` represents `q γ`, then `γ` acts on `N` by conjugation with `e`. -/
theorem conjugationActionOf_smul (q : Γ →* E ⧸ N) {γ : Γ} {e : E} (h : q γ = e) (n : N) :
    (letI := N.conjugationActionOf q; γ • n) = MulAut.conjNormal e n := by
  let := N.quotientConjugationAction
  change q γ • n = _
  rw [h, quotientConjugationAction_mk_smul]

/-- The pullback of `1 → N → E → E ⧸ N → 1` along `q` induces the action
`Subgroup.conjugationActionOf`. -/
theorem inducesAction_pullback_quotientExtension (q : Γ →* E ⧸ N) :
    letI := N.conjugationActionOf q
    (N.quotientExtension.pullback q).InducesAction := by
  let := N.conjugationActionOf q
  rw [GroupExtension.inducesAction_iff]
  intro x n
  apply (N.quotientExtension.pullback q).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  have h : q x.val.1 = (x.val.2 : E ⧸ N) := by
    simpa using (N.quotientExtension.mem_pullbackSubgroup q).1 x.property
  rw [GroupExtension.pullback_rightHom_apply, N.conjugationActionOf_smul q h]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp
  · simp

end Subgroup

namespace Subgroup

open TauCeti TauCeti.GroupExtension

variable {E Γ : Type} [Group E] [Group Γ] (N : Subgroup E) [N.Normal] [IsMulCommutative N]
  (q : Γ →* E ⧸ N)

/-- **The obstruction to lifting `q : Γ →* E ⧸ N` to `E`**, for an abelian normal subgroup `N`: the
class in `H²(Γ, N)` of the pullback of `1 → N → E → E ⧸ N → 1` along `q`. Here `Γ` acts on `N`
through `q` and conjugation. -/
noncomputable def liftObstruction :
    letI := N.conjugationActionOf q
    H2 (Rep.ofMulDistribMulAction Γ N) :=
  letI := N.conjugationActionOf q
  (factorSet (normalizeSection (N.quotientExtension.pullback q).surjInvRightHom)
    (normalizeSection_one _) (N.inducesAction_pullback_quotientExtension q)).cohomologyClass

/-- The obstruction is the class of the factor set of any normalized section of the pullback. -/
theorem liftObstruction_eq_cohomologyClass_factorSet
    (σ : (N.quotientExtension.pullback q).Section) (hσ : σ 1 = 1) :
    letI := N.conjugationActionOf q
    N.liftObstruction q =
      (factorSet σ hσ (N.inducesAction_pullback_quotientExtension q)).cohomologyClass :=
  letI := N.conjugationActionOf q
  cohomologyClass_factorSet_eq _ _ _ _ _

/-- **The obstruction vanishes exactly when `q` lifts to `E`.** -/
theorem liftObstruction_eq_zero_iff :
    N.liftObstruction q = 0 ↔ ∃ ℓ : Γ →* E, (QuotientGroup.mk' N).comp ℓ = q := by
  let := N.conjugationActionOf q
  have h := N.quotientExtension.nonempty_splitting_pullback_iff q
  rw [quotientExtension_rightHom] at h
  rw [← h, liftObstruction, ← FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero]
  exact (factorSetToGroupExtensionEquiv _ (normalizeSection_one _)
    (N.inducesAction_pullback_quotientExtension q)).nonempty_splitting_iff

end Subgroup

namespace TauCeti.HopfAlgebra

section Kernel

variable {k H R : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H] [CommRing R]
  [Algebra k R] {I : Ideal R}

/-- For `I * I = ⊥`, the points of `G(R)` over the identity of `G(R ⧸ I)` are the `k`-linear maps
from the cotangent space at the identity to `I`, which is written here as an ideal of `R ⧸ ⊥`. -/
theorem bijective_congruenceCotangentHom_bot (hI : I * I ≤ ⊥) :
    Function.Bijective (congruenceCotangentHom k H hI) := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).1 ?_, congruenceCotangentHom_surjective hI bot_le ?_⟩
  · rw [ker_congruenceCotangentHom, congruenceSubgroup_bot, Subgroup.bot_subgroupOf]
  · intro x
    refine ⟨(AlgEquiv.quotientBot k R).toAlgHom.comp x, AlgHom.ext fun h ↦ ?_⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x h)
    simp [← hr]

/-- For `I * I = ⊥`, the kernel of `G(R) → G(R ⧸ I)` is abelian. -/
theorem isMulCommutative_congruenceSubgroup (hI : I * I ≤ ⊥) :
    IsMulCommutative (congruenceSubgroup k H I) :=
  ⟨⟨fun x y ↦ (bijective_congruenceCotangentHom_bot hI).1 (by rw [map_mul, map_mul, mul_comm])⟩⟩

end Kernel

variable {k : Type*} {H R Γ : Type} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] [Group Γ] (I : Ideal R) [IsMulCommutative (congruenceSubgroup k H I)]
  (hlift : Function.Surjective ((Ideal.Quotient.mkₐ k I).comp : (H →ₐ[k] R) → H →ₐ[k] R ⧸ I))
  (φ : Γ →* WithConv (H →ₐ[k] R ⧸ I))

/-- A homomorphism `φ : Γ →* G(R ⧸ I)`, read in `G(R) ⧸ K` for the kernel `K` of reduction. -/
noncomputable abbrev toQuotientCongruenceSubgroup :
    Γ →* WithConv (H →ₐ[k] R) ⧸ congruenceSubgroup k H I :=
  (quotientCongruenceSubgroupEquiv k H I hlift).symm.toMonoidHom.comp φ

/-- **The obstruction to lifting `φ : Γ →* G(R ⧸ I)` to `G(R)`**: a class in `H²(Γ, K)`, where the
kernel `K` of `G(R) → G(R ⧸ I)` is abelian and `Γ` acts on it through `φ` and conjugation. The
kernel is abelian when `I * I = ⊥`, by
`TauCeti.HopfAlgebra.isMulCommutative_congruenceSubgroup`. The points of `G(R ⧸ I)` lift to `G(R)`
when `G` is formally smooth and `I` is nilpotent. -/
noncomputable def squareZeroObstruction :
    letI := (congruenceSubgroup k H I).conjugationActionOf (toQuotientCongruenceSubgroup I hlift φ)
    H2 (Rep.ofMulDistribMulAction Γ (congruenceSubgroup k H I)) :=
  (congruenceSubgroup k H I).liftObstruction (toQuotientCongruenceSubgroup I hlift φ)

/-- **The obstruction vanishes exactly when `φ` lifts to `G(R)`.** -/
theorem squareZeroObstruction_eq_zero_iff :
    squareZeroObstruction I hlift φ = 0 ↔
      ∃ ψ : Γ →* WithConv (H →ₐ[k] R), (AlgHom.mapValue (Ideal.Quotient.mkₐ k I)).comp ψ = φ := by
  rw [squareZeroObstruction, Subgroup.liftObstruction_eq_zero_iff]
  refine exists_congr fun ψ ↦ ?_
  rw [MonoidHom.ext_iff, MonoidHom.ext_iff]
  refine forall_congr' fun γ ↦ ?_
  simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, MulEquiv.coe_toMonoidHom]
  rw [MulEquiv.eq_symm_apply, quotientCongruenceSubgroupEquiv_mk]

end TauCeti.HopfAlgebra
