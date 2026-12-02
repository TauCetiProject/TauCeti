/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Regular
public import TauCeti.AlgebraicTopology.DGLocalSystem.Aspherical
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Monodromy
public import TauCeti.RepresentationTheory.LeftRegular

/-!
# Pulling back the regular DG local system along a map that moves the basepoint

The chains `C_*(Ω_a B; R)` on the Moore loops at `a` are a right DG module over themselves, the
regular DG local system at `a`. When `B` is aspherical at `a`, its homology is the group ring
`R[π₁(B, a)]` (`TauCeti.groupAlgebraLoopChainCohomologyAlgEquiv`), with the left regular
representation of the fundamental group (`TauCeti.regularCohomologyRepresentationEquiv`): the
right action of a loop of class `g⁻¹` becomes left multiplication by `g` after inverting the
group elements.

Pull it back along a map `f : B' → B`, changing its basepoint to `f y` along a Moore path `δ`
from `a` as `TauCeti.DGLocalSystemFamily.pullbackBasepointChange` does. By
`TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv`, the homology of the
result is `R[π₁(B, a)]`, on which `π₁(B', y)` acts by left multiplication through
`ψ = (δ-conjugation) ∘ f_* : π₁(B', y) → π₁(B, a)`
(`TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`). When `ψ` is injective this is
the free representation of `π₁(B', y)` on the cosets of the image of `ψ`
(`TauCeti.DGLocalSystem.pullbackBasepointChangeRegularFreeEquiv`, from
`Representation.freeEquivLeftRegularComp`): the homology of the pulled-back regular system is a
free module over `R[π₁(B', y)]` with one generator for each coset. These statements hold for any
DG local system whose homology is the regular representation
(`TauCeti.DGLocalSystem.pullbackBasepointChangeFreeEquiv`). The case of a map of degree `d` of
the circle is in `TauCeti.AlgebraicTopology.DGLocalSystem.Path.Family.Circle`.

## Main definitions

* `TauCeti.regularCohomologyRepresentationEquiv`: the homology of the regular DG local system of
  an aspherical space is the left regular representation.
* `TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`: the pullback of a DG local
  system with regular homology along a map moving the basepoint is the regular representation
  restricted along `ψ`.
* `TauCeti.DGLocalSystem.pullbackBasepointChangeFreeEquiv`,
  `TauCeti.DGLocalSystem.pullbackBasepointChangeRegularFreeEquiv`: when `ψ` is injective, it is
  free on the cosets of the image of `ψ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

noncomputable section

open CategoryTheory MonoidAlgebra
open scoped Topology

namespace TauCeti

universe u

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] (R : Type u) [CommRing R]

/-- **The regular DG local system of an aspherical space.** If `π_(n + 2)(B, a)` vanishes for
every `n`, the homology of the chains `C_*(Ω_a B; R)` on the Moore loops, a right DG module over
themselves, is the group ring `R[π₁(B, a)]` with the left regular representation of the
fundamental group. The monomial at `g` corresponds to the class of a loop of class `g⁻¹`
(`TauCeti.regularCohomologyRepresentationEquiv_single`). -/
def regularCohomologyRepresentationEquiv {a : B}
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B a)) :
    (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      (DGRightModuleCat.of
        (loopChain_isDGAlgebra B a R).isDGRightModule).isDGRightModule.cohomologyRepresentation :=
  .mk (mapDomainLinearEquiv R R (Equiv.inv _) ≪≫ₗ
      (groupAlgebraLoopChainCohomologyAlgEquiv R hB).toLinearEquiv ≪≫ₗ
      (loopChain_isDGAlgebra B a R).cohomologyEquivRegular) fun g ↦ LinearMap.ext fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single h r =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        Representation.ofMulAction_single, mapDomainLinearEquiv_single,
        AlgEquiv.toLinearEquiv_apply]
      rw [IsDGRightModule.cohomologyRepresentation_apply,
        IsDGAlgebra.cohomologyAction_cohomologyEquivRegular,
        groupAlgebraLoopChainCohomologyAlgEquiv_apply,
        groupAlgebraLoopChainCohomologyAlgEquiv_apply, ← map_mul]
      simp [single_mul_single, mul_inv_rev]

/-- The monomial at `g` corresponds to the class of `g⁻¹` in `H(Ω_a B; R)`. -/
@[simp]
theorem regularCohomologyRepresentationEquiv_single {a : B}
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B a)) (g : FundamentalGroup B a) (r : R) :
    regularCohomologyRepresentationEquiv R hB (single g r) =
      (loopChain_isDGAlgebra B a R).cohomologyEquivRegular
        (groupAlgebraToLoopChainCohomology B a R (single g⁻¹ r)) := by
  simp [regularCohomologyRepresentationEquiv]

namespace DGLocalSystem

universe v

variable {R} (f : C(B', B)) (y : B') {a : B}
  (M : DGRightModuleCat.{u, u, v} (loopChain_isDGAlgebra B a R))
  (δ : MoorePathBetween B a (f y))

/-- **The pullback of a DG local system with regular homology along a map moving the basepoint.**
Let `M` be a DG local system at `a` whose homology is the left regular representation of
`π₁(B, a)`, through `σ`; for instance the regular system of an aspherical space
(`TauCeti.regularCohomologyRepresentationEquiv`). Let `f : B' → B` be a map, `y` a point of `B'`
and `δ` a Moore path from `a` to `f y`. Changing the basepoint of `M` to `f y` and pulling back
along `f` gives a DG local system at `y` whose homology is `R[π₁(B, a)]`, on which `π₁(B', y)`
acts by left multiplication through `ψ = (δ-conjugation) ∘ f_* : π₁(B', y) → π₁(B, a)`. -/
def pullbackBasepointChangeLeftRegularEquiv
    (σ : (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      M.isDGRightModule.cohomologyRepresentation) :
    Representation.Equiv ((Representation.leftRegular R (FundamentalGroup B a)).comp
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
          (FundamentalGroup.map f y)))
      (((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj M)).isDGRightModule).cohomologyRepresentation :=
  let ψ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
    (FundamentalGroup.map f y)
  (Representation.Equiv.mk (ρ := (Representation.leftRegular R (FundamentalGroup B a)).comp ψ)
    (σ := M.isDGRightModule.cohomologyRepresentation.comp ψ) σ.toLinearEquiv
      fun g ↦ σ.isIntertwining' (ψ g)).trans
    (pullbackBasepointChangeCohomologyRepresentationEquiv f y M δ).symm

/-- The equivalence is `σ` followed by the inverse of
`TauCeti.DGLocalSystem.pullbackBasepointChangeCohomologyRepresentationEquiv`. -/
@[simp]
theorem pullbackBasepointChangeLeftRegularEquiv_apply
    (σ : (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (x : MonoidAlgebra R (FundamentalGroup B a)) :
    pullbackBasepointChangeLeftRegularEquiv f y M δ σ x =
      (pullbackBasepointChangeCohomologyRepresentationEquiv f y M δ).symm (σ x) :=
  (rfl)

/-- **The pullback of a DG local system with regular homology along a `π₁`-injective map is
free.** With the notation of `TauCeti.DGLocalSystem.pullbackBasepointChangeLeftRegularEquiv`, if
`ψ : π₁(B', y) → π₁(B, a)` is injective, the homology of the pullback is the free representation
of `π₁(B', y)` on the cosets `π₁(B, a) ⧸ ψ(π₁(B', y))`. -/
def pullbackBasepointChangeFreeEquiv
    (σ : (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (hψ : Function.Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      δ.toPath).symm.toMonoidHom.comp (FundamentalGroup.map f y))) :
    Representation.Equiv (Representation.free R (FundamentalGroup B' y) (FundamentalGroup B a ⧸
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
          (FundamentalGroup.map f y)).range))
      (((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj M)).isDGRightModule).cohomologyRepresentation :=
  (Representation.freeEquivLeftRegularComp R _ hψ).trans
    (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)

/-- The generator `single q (single g r)` of the free representation on the cosets corresponds to
the monomial `single (ψ g * q.out⁻¹) r` of `R[π₁(B, a)]`, where
`ψ = (δ-conjugation) ∘ f_*`. -/
theorem pullbackBasepointChangeFreeEquiv_single
    (σ : (Representation.leftRegular R (FundamentalGroup B a)).Equiv
      M.isDGRightModule.cohomologyRepresentation)
    (hψ : Function.Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      δ.toPath).symm.toMonoidHom.comp (FundamentalGroup.map f y)))
    (q : FundamentalGroup B a ⧸
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
        (FundamentalGroup.map f y)).range)
    (g : FundamentalGroup B' y) (r : R) :
    pullbackBasepointChangeFreeEquiv f y M δ σ hψ (Finsupp.single q (single g r)) =
      pullbackBasepointChangeLeftRegularEquiv f y M δ σ
        (single ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
          (FundamentalGroup.map f y g) * q.out⁻¹) r) :=
  congrArg (pullbackBasepointChangeLeftRegularEquiv f y M δ σ)
    (Representation.freeEquivLeftRegularComp_single R _ hψ q g r)

variable (R) in
/-- **The pullback of the regular DG local system along a `π₁`-injective map is free.** Let `B` be
aspherical at `a`, `f : B' → B` a map, `y` a point of `B'` and `δ` a Moore path from `a` to
`f y`, such that `ψ = (δ-conjugation) ∘ f_* : π₁(B', y) → π₁(B, a)` is injective. Changing the
basepoint of the regular DG local system `C_*(Ω_a B; R)` to `f y` and pulling back along `f` gives a
DG local system at `y` whose homology is the free representation of `π₁(B', y)` on the cosets
`π₁(B, a) ⧸ ψ(π₁(B', y))`. -/
def pullbackBasepointChangeRegularFreeEquiv (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B a))
    (hψ : Function.Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      δ.toPath).symm.toMonoidHom.comp (FundamentalGroup.map f y))) :
    Representation.Equiv (Representation.free R (FundamentalGroup B' y) (FundamentalGroup B a ⧸
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
          (FundamentalGroup.map f y)).range))
      (IsDGRightModule.cohomologyRepresentation ((pullback R f rfl).obj
        ((basepointChange R a (f y)).obj (DGRightModuleCat.of
          (loopChain_isDGAlgebra B a R).isDGRightModule))).isDGRightModule) :=
  pullbackBasepointChangeFreeEquiv f y _ δ (regularCohomologyRepresentationEquiv R hB) hψ

variable (R) in
/-- The generator `single q (single g r)` of the free representation on the cosets corresponds to
the monomial `single (ψ g * q.out⁻¹) r` of `R[π₁(B, a)]`, where `ψ = (δ-conjugation) ∘ f_*`; by
`TauCeti.regularCohomologyRepresentationEquiv_single`, it is `r` times the class of `[ℓ] ⊗ [δ]` in
the homology of the pullback, for `ℓ` a loop at `a` of class `q.out * (ψ g)⁻¹`. -/
theorem pullbackBasepointChangeRegularFreeEquiv_single
    (hB : ∀ n : ℕ, Subsingleton (π_ (n + 2) B a))
    (hψ : Function.Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      δ.toPath).symm.toMonoidHom.comp (FundamentalGroup.map f y)))
    (q : FundamentalGroup B a ⧸
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom.comp
        (FundamentalGroup.map f y)).range)
    (g : FundamentalGroup B' y) (r : R) :
    pullbackBasepointChangeRegularFreeEquiv R f y δ hB hψ (Finsupp.single q (single g r)) =
      pullbackBasepointChangeLeftRegularEquiv f y _ δ (regularCohomologyRepresentationEquiv R hB)
        (single ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm
          (FundamentalGroup.map f y g) * q.out⁻¹) r) :=
  pullbackBasepointChangeFreeEquiv_single f y _ δ _ hψ q g r

end DGLocalSystem

end TauCeti
