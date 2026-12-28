/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.GroupTheory.GroupExtension.LiftObstruction
public import TauCeti.GroupTheory.GroupExtension.Quotient.Action

/-!
# The obstruction to lifting a homomorphism along a square-zero ideal

Let `H` be a Hopf algebra over a commutative semiring `k` and let `G(R)` be the group of
`R`-points of `H`. Let `R` be a commutative ring with a `k`-algebra structure and `I` an ideal
of `R` with `I * I = ⊥`. The kernel `K` of `G(R) → G(R ⧸ I)` is abelian by
`TauCeti.HopfAlgebra.isMulCommutative_congruenceSubgroup`. When `k` and `H` are commutative rings,
`TauCeti.HopfAlgebra.congruenceSubgroupEquivCotangentHom` identifies `K` with the group of
`k`-linear maps from the cotangent space of `Spec H` at the identity to `I`.

The quotient `G(R) ⧸ K` acts on `K` by conjugation. Let `φ : Γ →* G(R ⧸ I)` be a homomorphism
from an abstract group such that each `φ γ` lifts to `G(R)`. Then `φ` makes `K` a `Γ`-module.
Its obstruction class in `H²(Γ, K)` vanishes exactly when `φ` lifts to a homomorphism into `G(R)`.

The class is `GroupExtension.liftObstruction` for the extension of `G(R) ⧸ K` by `K`. The kernel `K`
need not be central, and the action of `Γ` on `K` need not be trivial.

## Main definitions

* `Ideal.congruenceRep`: the integral representation of `Γ` on the congruence kernel.
* `Ideal.congruenceLiftObstruction`: the class in `H²(Γ, K)` of `φ : Γ →* G(R ⧸ I)`.

## Main results

* `Ideal.congruenceConjAction_smul`: `γ` acts on `K` by
  conjugation with
  each point of `G(R)` over `φ γ`.
* `Ideal.congruenceLiftObstruction_eq_zero_iff`: the class vanishes exactly when `φ` lifts to
  `G(R)`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.2.
* K. S. Brown, *Cohomology of Groups*, Springer, 1982, §IV.3.
-/

public section

open groupCohomology WithConv
open scoped IsMulCommutative

namespace Ideal

open TauCeti TauCeti.HopfAlgebra

attribute [local instance] Subgroup.quotientConjugationAction

/-- The action of `Γ` on the abelian congruence kernel is conjugation through the quotient lift. -/
noncomputable abbrev congruenceConjAction
    {k H R Γ : Type*} [CommSemiring k]
    [Semiring H] [_root_.HopfAlgebra k H] [CommRing R] [Algebra k R] [Monoid Γ] (I : Ideal R)
    [IsMulCommutative (congruenceSubgroup k H I)] (φ : Γ →* WithConv (H →ₐ[k] R ⧸ I))
    (hφ : ∀ γ, φ γ ∈ Set.range (quotientCongruenceSubgroupHom k H I)) :
    MulDistribMulAction Γ (congruenceSubgroup k H I) :=
  MulDistribMulAction.compHom (congruenceSubgroup k H I)
    (φ.codLift _ (quotientCongruenceSubgroupHom_injective I) hφ)

/-- Let `φ : Γ →* G(R ⧸ I)` be a homomorphism whose values lift to `G(R)`. If the point `x` of
`G(R)` lies over `φ γ`, then `γ` acts on the kernel `K` of reduction by conjugation with `x`. -/
theorem congruenceConjAction_smul
    {k H R Γ : Type*} [CommSemiring k]
    [Semiring H] [_root_.HopfAlgebra k H] [CommRing R] [Algebra k R] [Monoid Γ] (I : Ideal R)
    [IsMulCommutative (congruenceSubgroup k H I)] (φ : Γ →* WithConv (H →ₐ[k] R ⧸ I))
    (hφ : ∀ γ, φ γ ∈ Set.range (quotientCongruenceSubgroupHom k H I))
    {γ : Γ} {x : WithConv (H →ₐ[k] R)} (h : AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x = φ γ)
    (n : congruenceSubgroup k H I) :
    letI := I.congruenceConjAction φ hφ
    γ • n = MulAut.conjNormal x n :=
  Subgroup.quotientConjugationAction_compHom_smul _ _
    ((MonoidHom.codLift_apply_eq_iff ..).2
      ((quotientCongruenceSubgroupHom_mk I x).trans h)) n

section

variable {k : Type*} {H R Γ : Type*} [CommSemiring k] [Semiring H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] [Monoid Γ] (I : Ideal R) [IsMulCommutative (congruenceSubgroup k H I)]
  (φ : Γ →* WithConv (H →ₐ[k] R ⧸ I))
  (hφ : ∀ γ, φ γ ∈ Set.range (quotientCongruenceSubgroupHom k H I))

/-- The integral representation of `Γ` on the additive form of the congruence kernel. -/
noncomputable abbrev congruenceRep : Rep ℤ Γ :=
  letI := I.congruenceConjAction φ hφ
  Rep.ofMulDistribMulAction Γ (congruenceSubgroup k H I)

/-- The representation acts by conjugation by any lift of the given group element. -/
theorem congruenceRep_ρ_apply {γ : Γ} {x : WithConv (H →ₐ[k] R)}
    (h : AlgHom.mapValue (Ideal.Quotient.mkₐ k I) x = φ γ)
    (n : congruenceSubgroup k H I) :
    (I.congruenceRep φ hφ).ρ γ (Additive.ofMul n) = Additive.ofMul (MulAut.conjNormal x n) := by
  let _ := I.congruenceConjAction φ hφ
  exact (Rep.ofMulDistribMulAction_ρ_apply_apply γ (Additive.ofMul n)).trans
    (congrArg Additive.ofMul (I.congruenceConjAction_smul φ hφ h n))

end

variable {k : Type*} {H R Γ : Type} [CommSemiring k] [Semiring H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] [Group Γ] (I : Ideal R) [IsMulCommutative (congruenceSubgroup k H I)]
  (φ : Γ →* WithConv (H →ₐ[k] R ⧸ I))
  (hφ : ∀ γ, φ γ ∈ Set.range (quotientCongruenceSubgroupHom k H I))

/-- **The obstruction to lifting `φ : Γ →* G(R ⧸ I)` to `G(R)`**, if each value `φ γ` lifts: a class
in `H²(Γ, K)`, where the kernel `K` of `G(R) → G(R ⧸ I)` is abelian and `Γ` acts on it through `φ`
and conjugation. The kernel is abelian when `I * I = ⊥`, by
`TauCeti.HopfAlgebra.isMulCommutative_congruenceSubgroup`. All points of `G(R ⧸ I)` lift to `G(R)`
when `G` is formally smooth and `I` is nilpotent, and then
`TauCeti.HopfAlgebra.quotientCongruenceSubgroupHom_surjective` gives `hφ`. -/
noncomputable def congruenceLiftObstruction : H2 (I.congruenceRep φ hφ) :=
  letI := I.congruenceConjAction φ hφ
  (congruenceSubgroup k H I).quotientExtension.liftObstruction
    (φ.codLift _ (quotientCongruenceSubgroupHom_injective I) hφ)
    ((congruenceSubgroup k H I).quotientExtension_inducesAction.pullback _)

/-- The obstruction is the lifting obstruction of the extension of `G(R) ⧸ K` by `K`. -/
theorem congruenceLiftObstruction_def :
    letI := I.congruenceConjAction φ hφ
    I.congruenceLiftObstruction φ hφ =
      (congruenceSubgroup k H I).quotientExtension.liftObstruction
        (φ.codLift _ (quotientCongruenceSubgroupHom_injective I) hφ)
        ((congruenceSubgroup k H I).quotientExtension_inducesAction.pullback _) :=
  (rfl)

/-- **The obstruction vanishes exactly when `φ` lifts to `G(R)`.** -/
theorem congruenceLiftObstruction_eq_zero_iff :
    I.congruenceLiftObstruction φ hφ = 0 ↔
      ∃ ψ : Γ →* WithConv (H →ₐ[k] R), (AlgHom.mapValue (Ideal.Quotient.mkₐ k I)).comp ψ = φ := by
  let _ := I.congruenceConjAction φ hφ
  rw [congruenceLiftObstruction, GroupExtension.liftObstruction_eq_zero_iff,
    Subgroup.quotientExtension_rightHom]
  refine exists_congr fun ψ ↦ ?_
  rw [MonoidHom.ext_iff, MonoidHom.ext_iff]
  refine forall_congr' fun γ ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply, eq_comm,
    MonoidHom.codLift_apply_eq_iff, quotientCongruenceSubgroupHom_mk]

end Ideal
