/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The centralizer of a crossed cocycle as a closed subgroup scheme

The fixed-point subgroup scheme of a twisted action represents the stabilizer of the cocycle.

The orbit map identifies the coinvariants of this stabilizer with the image of its map
on rings when the inclusion of that image is effective. For the trivial cocycle
the stabilizer is the fixed subgroup of the original action.

## Main results

* `TauCeti.CommHopfAlgCat.range_mapDomain_mkFixedPoints_cocycleTwist`: the fixed points of
  the twisted action represent the stabilizer of the cocycle.
* `CategoryTheory.Functor.CorepresentableBy.range_crossedCocycleOrbitHom_eq_coinvariants`: the
  orbit ring of any cocycle is the coinvariant algebra of its stabilizer under the effectiveness
  hypothesis above.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*,
  Propositions 1.1 and 1.2.
-/

public section

open CategoryTheory WithConv
open _root_.CommHopfAlgCat (innerAut innerAut_asIso)

namespace TauCeti.CommHopfAlgCat

universe u w w'

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Θ : Type w} [Monoid Θ]

/-- **The centralizer of a crossed cocycle is representable.** The `A`-points of the fixed-point
subgroup scheme of the twisted action are the elements of `G(A)` that stabilize the cocycle `c` for
the gauge action. -/
theorem range_mapDomain_mkFixedPoints_cocycleTwist (ρ : Θ →* Aut H)
    (c : CrossedCocycle (pointsAction ρ R)) (A : Type w') [CommRing A] [Algebra R A] :
    (BialgHom.mapDomain (A := A)
      (mkFixedPoints fun θ ↦ (cocycleTwist ρ c θ).asIso.hom).hom).range =
      MulAction.stabilizer (WithConv (H →ₐ[R] A)) (mapCocycle c A) := by
  ext g
  rw [← SetLike.mem_coe, MonoidHom.coe_range, range_mapDomain_mkFixedPoints, Set.mem_ofPred_eq,
    MulAction.mem_stabilizer_iff, CrossedCocycle.ext_iff]
  simp only [← pointsAction_symm_apply]
  refine forall_congr' fun θ ↦ ?_
  rw [MulEquiv.symm_apply_eq, eq_comm, pointsAction_cocycleTwist, CrossedCocycle.twistAction_apply,
    CrossedCocycle.smul_apply, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

end TauCeti.CommHopfAlgCat

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti TauCeti.CommHopfAlgCat

universe u w

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R} {Θ : Type w} [Monoid Θ]
  {ρ : Θ →* Aut H} {A : CommAlgCat.{u} R}

/-- Two points send a cocycle to the same point precisely when their ratio belongs to
the fixed subgroup of its twisted action. -/
private theorem orbit_fiber_iff (e : (cocycleFunctor ρ).CorepresentableBy A)
    (c : CrossedCocycle (pointsAction ρ R)) (S : CommAlgCat.{u} R)
    (g h : WithConv (H →ₐ[R] S)) :
    g.ofConv.comp (crossedCocycleOrbitHom e c) = h.ofConv.comp (crossedCocycleOrbitHom e c) ↔
      g⁻¹ * h ∈ quotientPointsSubgroup H
        (fixedPointsHopfIdeal fun θ ↦ (cocycleTwist ρ c θ).asIso.hom) S := by
  have hs := range_mapDomain_mkFixedPoints_cocycleTwist ρ c S
  rw [mkFixedPoints] at hs
  rw [quotientPointsSubgroup, quotientPointsHom_hom, hs,
    ← TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer,
    comp_crossedCocycleOrbitHom e, comp_crossedCocycleOrbitHom e]
  exact ⟨fun hgh ↦ ((e.homEquiv (Y := .of R S)).symm.injective
    (CommAlgCat.hom_ext hgh)), fun hgh ↦
    congrArg (fun c ↦ ((e.homEquiv (Y := .of R S)).symm c).hom) hgh⟩

-- Not a simp rule: the inclusion of the orbit ring must be effective.
/-- If the inclusion of the orbit ring of a crossed cocycle is effective, the orbit ring
is the coinvariant algebra of the fixed subgroup of the twisted action. -/
theorem range_crossedCocycleOrbitHom_eq_coinvariants
    (e : (cocycleFunctor ρ).CorepresentableBy A) (c : CrossedCocycle (pointsAction ρ R))
    (hf : Algebra.IsEffective (crossedCocycleOrbitHom e c).range H) :
    (crossedCocycleOrbitHom e c).range =
      (fixedPointsHopfIdeal fun θ ↦ (cocycleTwist ρ c θ).asIso.hom).coinvariants := by
  let f := crossedCocycleOrbitHom e c
  refine (Subalgebra.range_val f.range).symm.trans ?_
  symm
  apply HopfIdeal.coinvariants_eq_range_of_isEffective f.range.val hf
  intro S g h
  rw [AlgHom.comp_val_range_eq_iff, orbit_fiber_iff e c S g h]

end CategoryTheory.Functor.CorepresentableBy
