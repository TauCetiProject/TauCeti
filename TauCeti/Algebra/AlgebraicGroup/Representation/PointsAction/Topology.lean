/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Coordinate
import TauCeti.LinearAlgebra.Dual.FiniteProjective

/-!
# Continuity of the action of points on a representation

Let `G = Spec H` be an affine group scheme over a commutative ring `R`, let `V` be a representation
of `G` on a finite projective `R`-module, and let `A` be a topological `R`-algebra. The group `G(A)`
carries the point topology, the coarsest one for which the evaluations `x ↦ x h` with `h ∈ H` are
continuous, and the group of automorphisms of `A ⊗[R] V` carries the topology induced by an
automorphism and its inverse. This file shows that the action
`TauCeti.Comodule.pointsAction V : G(A) → GL(A ⊗[R] V)` is continuous, and that it is a closed
embedding when `V` is faithful and `A` is a T1 space. So a compact subset of `GL(A ⊗[R] V)`, such as
the stabilizer of a lattice over a nonarchimedean local field, has a compact preimage in `G(A)`.
It also shows that a closed orbit in `A ⊗[R] V` of a vector of a subrepresentation is closed in the
subrepresentation.

## Main declarations

* `TauCeti.Comodule.continuous_endOfPoint`: the endomorphism given by a point depends continuously
  on the point.
* `TauCeti.Comodule.continuous_pointsAction`: points act continuously.
* `TauCeti.Comodule.isClosed_range_endOfPoint_of_injective`: a vector whose image under an injective
  morphism of representations has closed orbit has closed orbit.
* `TauCeti.Comodule.IsFaithful.isClosedEmbedding_pointsAction`: for a faithful representation the
  action is a closed embedding.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Proposition 2.1, p. 2.
-/

public section

open Topology WithConv
open scoped TensorProduct

namespace TauCeti.Comodule

universe u

section Bialgebra

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [AddCommMonoid V]
  [Module R V] [Comodule R H V] [CommSemiring A] [Algebra R A] [TopologicalSpace A]

variable (V) in
/-- **Points act by endomorphisms that depend continuously on them.** For a finite projective module
`V` with a coaction of `H`, the endomorphism of `A ⊗[R] V` given by a point `x` is a continuous
function of `x`, for the point topology and the module topology of `Module.End A (A ⊗[R] V)`. -/
@[fun_prop]
theorem continuous_endOfPoint [Module.Projective R V] [Module.Finite R V] :
    Continuous fun x : WithConv (H →ₐ[R] A) ↦ endOfPoint V x.ofConv := by
  let : TopologicalSpace (A ⊗[R] V) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[R] V) := ⟨rfl⟩
  have : ContinuousAdd (A ⊗[R] V) := IsModuleTopology.toContinuousAdd A _
  have : ContinuousSMul A (A ⊗[R] V) := IsModuleTopology.toContinuousSMul A _
  have : ContinuousAdd (Module.End A (A ⊗[R] V)) := IsModuleTopology.toContinuousAdd A _
  -- the image of `1 ⊗ v` is a continuous function of the point
  have hv (t : V ⊗[R] H) : Continuous fun x : WithConv (H →ₐ[R] A) ↦
      TensorProduct.comm R V A (x.ofConv.toLinearMap.lTensor V t) := by
    induction t using TensorProduct.inductionOn with
    | tmul w h =>
      refine ((PointTopology.continuous_eval_ofConv h).smul
        (continuous_const (y := (1 : A) ⊗ₜ[R] w))).congr fun x ↦ ?_
      simp [TensorProduct.smul_tmul']
    | add t₁ t₂ h₁ h₂ => simpa only [map_add] using! h₁.add h₂
  -- an endomorphism depends linearly on its values on the vectors `w i` of a dual basis
  obtain ⟨n, w, φ, hw⟩ := exists_sum_dual_smul_eq (R := R) (M := V)
  have h := continuous_finsetSum Finset.univ fun i _ ↦
    (IsModuleTopology.continuous_of_linearMap ((LinearMap.smulRightₗ : _ →ₗ[A] A ⊗[R] V →ₗ[A]
      Module.End A (A ⊗[R] V)) ((φ i).baseChange A))).comp (hv (Comodule.coact (w i)))
  refine h.congr fun x ↦ ?_
  ext m
  conv_rhs => rw [← hw m]
  simp [map_sum]

/-- **Closed orbits in a subrepresentation.** Let `f : W → V` be an injective morphism of
representations and `A` a flat topological algebra. If the orbit of `f w` is closed in `A ⊗[R] V`,
then the orbit of `w` is closed in `A ⊗[R] W`, for the module topologies. -/
theorem isClosed_range_endOfPoint_of_injective {W : Type*} [AddCommMonoid W] [Module R W]
    [Comodule R H W] [Module.Flat R A] [TopologicalSpace (A ⊗[R] V)] [IsModuleTopology A (A ⊗[R] V)]
    [TopologicalSpace (A ⊗[R] W)] [IsModuleTopology A (A ⊗[R] W)] {f : Hom R H W V}
    (hf : Function.Injective f) {w : W}
    (h : IsClosed (Set.range fun g : H →ₐ[R] A ↦ endOfPoint V g (1 ⊗ₜ[R] f w))) :
    IsClosed (Set.range fun g : H →ₐ[R] A ↦ endOfPoint W g (1 ⊗ₜ[R] w)) := by
  have hι : Function.Injective (f.toLinearMap.baseChange A) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  have hcont : Continuous (f.toLinearMap.baseChange A) := by
    have : ContinuousAdd (A ⊗[R] V) := IsModuleTopology.toContinuousAdd A _
    have : ContinuousSMul A (A ⊗[R] V) := IsModuleTopology.toContinuousSMul A _
    exact IsModuleTopology.continuous_of_linearMap _
  have hg (g : H →ₐ[R] A) :
      f.toLinearMap.baseChange A (endOfPoint W g (1 ⊗ₜ[R] w)) = endOfPoint V g (1 ⊗ₜ[R] f w) :=
    (LinearMap.congr_fun (baseChange_comp_endOfPoint f g) (1 ⊗ₜ[R] w)).trans (by simp)
  convert h.preimage hcont
  ext x
  simp only [Set.mem_range, Set.mem_preimage, ← hg, hι.eq_iff]

end Bialgebra

section HopfAlgebra

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [AddCommMonoid V]
  [Module R V] [Comodule R H V] [CommSemiring A] [Algebra R A] [TopologicalSpace A]

variable (V) in
/-- **Points act continuously.** For a representation `V` of an affine group `G` on a finite
projective module, the action of `G(A)` on `A ⊗[R] V` is continuous for the point topology on `G(A)`
and the topology of `GL(A ⊗[R] V)` induced by an automorphism and its inverse. -/
@[fun_prop]
theorem continuous_pointsAction [Module.Projective R V] [Module.Finite R V] :
    Continuous (pointsAction (R := R) (H := H) (A := A) V) := by
  simp only [continuous_linearEquiv_iff, ← map_inv, pointsAction_toLinearMap]
  exact ⟨continuous_endOfPoint V, (continuous_endOfPoint V).comp continuous_inv⟩

end HopfAlgebra

/-- **A faithful representation embeds the points as a closed subgroup.** If `V` is a faithful
representation of `G`, that is, if `G → GL(V)` is a closed immersion, and `A` is a T1 topological
ring, then `G(A) → GL(A ⊗[R] V)` is a closed embedding. -/
theorem IsFaithful.isClosedEmbedding_pointsAction {R H V : Type u} [CommRing R] [CommRing H]
    [HopfAlgebra R H] [AddCommGroup V] [Module R V] [Comodule R H V]
    (hV : IsFaithful (k := R) (H := H) (V := V)) {A : Type*} [CommRing A] [Algebra R A]
    [TopologicalSpace A] [IsTopologicalRing A] [T1Space A] :
    IsClosedEmbedding (pointsAction (R := R) (H := H) (A := A) V) := by
  obtain ⟨n, b, -⟩ := isFaithful_def.mp hV
  let e : GeneralLinear.ClosedImmersion R H :=
    ⟨n, coordinateBialgHom b, (coordinateBialgHom_surjective_iff_isFaithful b).mpr hV⟩
  have h : ⇑(pointsAction (R := R) (H := H) (A := A) V) =
      (b.baseChange A).matrixLinearContinuousMulEquiv.toHomeomorph ∘ e.onPoints A := by
    ext1 x
    rw [Function.comp_apply, e.onPoints_eq A x,
      ← pointsMulEquivOfBasis_mapDomain_coordinateBialgHom b x,
      GeneralLinear.pointsMulEquivOfBasis_apply]
    simp [e]
  rw [h]
  exact (b.baseChange A).matrixLinearContinuousMulEquiv.toHomeomorph.isClosedEmbedding.comp
    (e.isClosedEmbedding_onPoints A)

end TauCeti.Comodule
