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
on rings when the group is faithfully flat over this image. For the trivial cocycle
the stabilizer is the fixed subgroup of the original action.

## Main results

* `range_mapDomain_mkFixedPoints_cocycleTwist`: the fixed points of the twisted action
  represent the stabilizer of the cocycle.
* `injective_canonicalMap_fixedPointsHopfIdeal`: the canonical map for the fixed subgroup
  of a small monoid acting on a flat affine group over a commutative ring is injective.
* `range_crossedCocycleOrbitHom_eq_coinvariants`: the orbit ring of any cocycle is the
  coinvariant algebra of its stabilizer under the faithful flatness hypothesis above.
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

/-- Let a small monoid act on a flat affine group `Spec H` over a commutative ring `R`.
For the ideal `I` of the fixed subgroup and its coinvariant algebra `B`, the canonical map
`H ⊗[B] H → H ⊗[R] (H ⧸ I)` is injective. -/
theorem injective_canonicalMap_fixedPointsHopfIdeal [Small.{u} Θ] [Module.Flat R H]
    (ρ : Θ →* Aut H) :
    Function.Injective (fixedPointsHopfIdeal fun θ ↦ (ρ θ).asIso.hom).canonicalMap := by
  let e := (cocycleFunctor.{u, u, w, u} ρ).corepresentableBy
  let I := fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom
  have hfibre (S : CommAlgCat.{u} R) (g h : WithConv (H →ₐ[R] S)) :
      g.ofConv.comp (crossedCocycleOrbitHom e 1) = h.ofConv.comp (crossedCocycleOrbitHom e 1) ↔
        g⁻¹ * h ∈ quotientPointsSubgroup H I S := by
    simpa only [cocycleTwist_one] using orbit_fibre_iff e 1 S g h
  have hr := HopfIdeal.range_le_coinvariants_of_fibre_iff (crossedCocycleOrbitHom e 1) hfibre
  -- The fibre of the trivial orbit at the identity coset cuts out the fixed subgroup.
  let J := Ideal.span {x : H | x ∈ I.coinvariants ∧ Coalgebra.counit (R := R) x = 0}
  let S := CommAlgCat.of R (H ⧸ J)
  let q : WithConv (H →ₐ[R] S) := toConv (Ideal.Quotient.mkₐ R J)
  have hq : q ∈ quotientPointsSubgroup H I S := by
    have h := (hfibre S 1 q).mp (by
      ext a
      let x := crossedCocycleOrbitHom e 1 a
      have hx : x ∈ I.coinvariants := hr ⟨a, rfl⟩
      have hz : x - algebraMap R H (Coalgebra.counit (R := R) x) ∈ J :=
        Ideal.subset_span ⟨I.coinvariants.sub_mem hx (I.coinvariants.algebraMap_mem _),
          by rw [map_sub, Bialgebra.counit_algebraMap, sub_self]⟩
      have hm := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hz
      rw [map_sub, sub_eq_zero] at hm
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.convOne_apply]
      exact (((Ideal.Quotient.mkₐ R J).commutes _).symm.trans hm.symm))
    simpa only [inv_one, one_mul] using h
  rw [HopfIdeal.canonicalMap_injective_iff_toIdeal_eq_span_coinvariants_counit_eq_zero]
  refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    (HopfIdeal.span_coinvariants_counit_eq_zero_le I)
  exact (mem_quotientPointsSubgroup_iff H I S q).mp hq x (HopfIdeal.mem_toIdeal.mp hx)

-- Not a simp rule: this identification requires faithful flatness over the orbit ring.
/-- If the orbit map of a crossed cocycle is faithfully flat onto its image, its image
ring is the coinvariant algebra of the fixed subgroup of the twisted action. -/
theorem range_crossedCocycleOrbitHom_eq_coinvariants
    (e : (cocycleFunctor ρ).CorepresentableBy A) (c : CrossedCocycle (pointsAction ρ R))
    (hf : (crossedCocycleOrbitHom e c).range.val.toRingHom.FaithfullyFlat) :
    (crossedCocycleOrbitHom e c).range =
      (fixedPointsHopfIdeal fun θ ↦ (cocycleTwist ρ c θ).asIso.hom).coinvariants := by
  let f := crossedCocycleOrbitHom e c
  let B := f.range
  have : Module.FaithfullyFlat B H := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  refine (Subalgebra.range_val B).symm.trans ?_
  symm
  apply HopfIdeal.coinvariants_eq_range_of_isEffective B.val
    (Algebra.IsEffective.of_faithfullyFlat B H)
  intro S g h
  rw [← orbit_fibre_iff e c S g h]
  constructor
  · intro he
    exact AlgHom.ext fun a ↦ AlgHom.congr_fun he (⟨f a, a, rfl⟩ : B)
  · intro he
    apply AlgHom.ext
    rintro ⟨_, a, rfl⟩
    exact AlgHom.congr_fun he a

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
  rwa [range_crossedCocycleOrbitHom_eq_coinvariants e 1 hf, cocycleTwist_one] at hf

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
