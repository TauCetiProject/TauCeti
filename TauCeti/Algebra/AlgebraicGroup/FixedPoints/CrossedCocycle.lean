/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Descent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle.Orbit

/-!
# The centralizer of a crossed cocycle as a closed subgroup scheme

The fixed-point subgroup scheme of a twisted action represents the stabilizer of the cocycle.

The orbit map identifies the coinvariants of this stabilizer with the image of its map
on rings when the inclusion of that image is effective. For the trivial cocycle
the stabilizer is the fixed subgroup of the original action.

## Main results

* `range_mapDomain_mkFixedPoints_cocycleTwist`: the fixed points of the twisted action
  represent the stabilizer of the cocycle.
* `injective_canonicalMap_fixedPointsHopfIdeal`: the canonical map for the fixed subgroup
  of any monoid acting on a flat affine group over a commutative ring is injective.
* `range_crossedCocycleOrbitHom_eq_coinvariants`: the orbit ring of any cocycle is the
  coinvariant algebra of its stabilizer under the effectiveness hypothesis above.
* `faithfullyFlat_coinvariants_fixedPointsHopfIdeal`: for a smooth affine group over a field
  and a finite group action of invertible order, the coordinate ring is faithfully flat
  over the coinvariants of the fixed subgroup.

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

open CategoryTheory.Functor.CorepresentableBy

variable {ρ : Θ →* Aut H} {A : CommAlgCat.{u} R}

/-- Two points send a cocycle to the same point precisely when their ratio belongs to
the fixed subgroup of its twisted action. -/
private theorem orbit_fibre_iff (e : (cocycleFunctor ρ).CorepresentableBy A)
    (c : CrossedCocycle (pointsAction ρ R)) (S : CommAlgCat.{u} R)
    (g h : WithConv (H →ₐ[R] S)) :
    g.ofConv.comp (crossedCocycleOrbitHom e c) = h.ofConv.comp (crossedCocycleOrbitHom e c) ↔
      g⁻¹ * h ∈ quotientPointsSubgroup H
        (fixedPointsHopfIdeal fun θ ↦ (cocycleTwist ρ c θ).asIso.hom) S := by
  have hs := range_mapDomain_mkFixedPoints_cocycleTwist ρ c S
  rw [mkFixedPoints] at hs
  rw [quotientPointsSubgroup, quotientPointsHom_hom, hs,
    MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff,
    comp_crossedCocycleOrbitHom e, comp_crossedCocycleOrbitHom e]
  exact ⟨fun hgh ↦ ((e.homEquiv (Y := .of R S)).symm.injective
    (CommAlgCat.hom_ext hgh)).symm, fun hgh ↦
    congrArg (fun c ↦ ((e.homEquiv (Y := .of R S)).symm c).hom) hgh.symm⟩

/-- Let a monoid act on a flat affine group `Spec H` over a commutative ring `R`.
For the ideal `I` of the fixed subgroup and its coinvariant algebra `B`, the canonical map
`H ⊗[B] H → H ⊗[R] (H ⧸ I)` is injective. -/
theorem injective_canonicalMap_fixedPointsHopfIdeal [Module.Flat R H]
    (ρ : Θ →* Aut H) :
    Function.Injective (fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom).canonicalMap := by
  -- The image monoid acts with the same fixed points and lies in the universe of H.
  let σ : MonoidHom.mrange ρ →* Aut H := (MonoidHom.mrange ρ).subtype
  have hI : fixedPointsHopfIdeal (fun θ ↦ (ρ θ).asIso.hom) =
      fixedPointsHopfIdeal (fun γ ↦ (σ γ).asIso.hom) := by
    rw [fixedPointsHopfIdeal_def, fixedPointsHopfIdeal_def]
    exact ρ.mrangeRestrict_surjective.iSup_comp fun γ : MonoidHom.mrange ρ ↦
      equalizerHopfIdeal (σ γ).asIso.hom (𝟙 H)
  rw [hI]
  let e := (cocycleFunctor.{u, u, u, u} σ).corepresentableBy
  apply HopfIdeal.canonicalMap_injective_of_fibre_iff (crossedCocycleOrbitHom e 1)
  intro S g h
  simpa only [cocycleTwist_one] using orbit_fibre_iff e 1 S g h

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
  rw [← AlgHom.cancel_right f.rangeRestrict_surjective, AlgHom.comp_assoc, AlgHom.comp_assoc,
    f.val_comp_rangeRestrict, orbit_fibre_iff e c S g h]

variable {k : Type u} [Field k] {G : _root_.CommHopfAlgCat.{u} k}
  {Γ : Type w} [Group Γ] [Algebra.Smooth k G]

/-- Over an algebraically closed field, the coordinate ring of a smooth affine group is
faithfully flat over the coinvariants of the fixed subgroup of a finite group action
of invertible order. -/
private theorem faithfullyFlat_coinvariants_fixedPointsHopfIdeal_of_isAlgClosed [IsAlgClosed k]
    (ρ : Γ →* Aut G) (hΓ : IsUnit (Nat.card Γ : k)) :
    (fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).coinvariants.val.toRingHom.FaithfullyFlat := by
  have : _root_.Finite Γ := Nat.finite_of_card_ne_zero fun h ↦ hΓ.ne_zero (by rw [h, Nat.cast_zero])
  let e := (cocycleFunctor.{u, u, w, u} ρ).corepresentableBy
  have hf := e.faithfullyFlat_range_crossedCocycleOrbitHom hΓ 1
  have : Module.FaithfullyFlat (crossedCocycleOrbitHom e 1).range G :=
    RingHom.faithfullyFlat_algebraMap_iff.mp hf
  have he := Algebra.IsEffective.of_faithfullyFlat (crossedCocycleOrbitHom e 1).range G
  rwa [range_crossedCocycleOrbitHom_eq_coinvariants e 1 he, cocycleTwist_one] at hf

/-- Let a finite group of invertible order act on a smooth affine group over a field.
The coordinate ring is faithfully flat over the coinvariants of the fixed subgroup. -/
theorem faithfullyFlat_coinvariants_fixedPointsHopfIdeal
    (ρ : Γ →* Aut G) (hΓ : IsUnit (Nat.card Γ : k)) :
    (fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).coinvariants.val.toRingHom.FaithfullyFlat := by
  let K := AlgebraicClosure k
  have hK : IsUnit (Nat.card Γ : K) := by
    simpa only [map_natCast] using hΓ.map (algebraMap k K)
  have hI : baseChangeHopfIdeal (K := K) (fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom) =
      fixedPointsHopfIdeal fun γ ↦ (baseChangeAction K ρ γ).asIso.hom := by
    simp only [baseChangeHopfIdeal_fixedPointsHopfIdeal, baseChangeAction_asIso_hom]
  apply (faithfullyFlat_coinvariants_baseChange_iff (S := K) _).mp
  rw [hI]
  have : Algebra.Smooth K (baseChange (K := K) G) := Algebra.Smooth.baseChange k G K
  exact faithfullyFlat_coinvariants_fixedPointsHopfIdeal_of_isAlgClosed (baseChangeAction K ρ) hK

end TauCeti.CommHopfAlgCat
