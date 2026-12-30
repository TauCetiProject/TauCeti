/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# The centralizer of a crossed cocycle as a closed subgroup scheme

The fixed-point subgroup scheme of a twisted action represents the stabilizer of the cocycle.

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
open scoped TensorProduct

variable {k : Type u} [Field k]
variable {G : _root_.CommHopfAlgCat.{u} k} {Γ : Type w} [Group Γ]
  {ρ : Γ →* Aut G} {A : CommAlgCat.{u} k}

/-- Two points send the trivial cocycle to the same point precisely when their ratio
belongs to the fixed subgroup. -/
private theorem orbit_fibre_iff
    (e : (CommHopfAlgCat.cocycleFunctor ρ).CorepresentableBy A) {S : CommAlgCat.{u} k}
    (g h : WithConv (G →ₐ[k] S)) :
    g.ofConv.comp (crossedCocycleOrbitHom e 1) = h.ofConv.comp (crossedCocycleOrbitHom e 1) ↔
      g⁻¹ * h ∈ quotientPointsSubgroup G
        (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom) S := by
  have hs := range_mapDomain_mkFixedPoints_cocycleTwist ρ 1 S
  rw [cocycleTwist_one] at hs
  have he : quotientPointsSubgroup G
      (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom) S =
      MulAction.stabilizer (WithConv (G →ₐ[k] S)) (mapCocycle (ρ := ρ) 1 S) := hs
  rw [he, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff,
    comp_crossedCocycleOrbitHom e, comp_crossedCocycleOrbitHom e]
  exact ⟨fun hgh ↦ ((e.homEquiv (Y := .of k S)).symm.injective
    (CommAlgCat.hom_ext hgh)).symm, fun hgh ↦
    congrArg (fun c ↦ ((e.homEquiv (Y := .of k S)).symm c).hom) hgh.symm⟩

/-- Functions pulled back from the trivial orbit are fixed under right translation. -/
private theorem orbit_range_le_coinvariants
    (e : (CommHopfAlgCat.cocycleFunctor ρ).CorepresentableBy A) :
    (crossedCocycleOrbitHom e 1).range ≤
      (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).coinvariants := by
  rintro _ ⟨a, rfl⟩
  apply HopfIdeal.mem_coinvariants_iff_forall_mul.mpr
  intro S g n hn
  have he := (orbit_fibre_iff e (S := S) g (g * n)).mpr (by rwa [inv_mul_cancel_left])
  exact (AlgHom.congr_fun he a).symm

/-- The fibre of the trivial orbit map over the identity coset cuts out the fixed subgroup,
so the canonical map for the fixed subgroup is injective. -/
theorem injective_canonicalMap_fixedPointsHopfIdeal [Small.{u} Γ] (ρ : Γ →* Aut G) :
    Function.Injective
      (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).canonicalMap := by
  let e := (CommHopfAlgCat.cocycleFunctor.{u, u, w, u} ρ).corepresentableBy
  let I := CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom
  let J := Ideal.span {x : G | x ∈ I.coinvariants ∧ Coalgebra.counit (R := k) x = 0}
  let S := CommAlgCat.of k (G ⧸ J)
  let q : WithConv (G →ₐ[k] S) := toConv (Ideal.Quotient.mkₐ k J)
  have hq : q ∈ quotientPointsSubgroup G I S := by
    have h := (orbit_fibre_iff e (S := S) 1 q).mp (by
      ext a
      let x := crossedCocycleOrbitHom e 1 a
      have hx : x ∈ I.coinvariants := orbit_range_le_coinvariants e ⟨a, rfl⟩
      have hz : x - algebraMap k G (Coalgebra.counit (R := k) x) ∈ J :=
        Ideal.subset_span ⟨I.coinvariants.sub_mem hx (I.coinvariants.algebraMap_mem _),
          by rw [map_sub, Bialgebra.counit_algebraMap, sub_self]⟩
      have hm := (Ideal.Quotient.eq_zero_iff_mem (I := J)).mpr hz
      rw [map_sub, sub_eq_zero] at hm
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.convOne_apply]
      exact (((Ideal.Quotient.mkₐ k J).commutes _).symm.trans hm.symm))
    simpa only [inv_one, one_mul] using h
  rw [HopfIdeal.canonicalMap_injective_iff_toIdeal_eq_span_coinvariants_counit_eq_zero]
  refine le_antisymm (fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    (HopfIdeal.span_coinvariants_counit_eq_zero_le I)
  exact (mem_quotientPointsSubgroup_iff G I S q).mp hq x (HopfIdeal.mem_toIdeal.mp hx)

/-- If the trivial orbit map is faithfully flat onto its image, its image ring consists
of exactly the coinvariants of the fixed subgroup. -/
theorem range_crossedCocycleOrbitHom_one_eq_coinvariants
    (e : (CommHopfAlgCat.cocycleFunctor ρ).CorepresentableBy A)
    (hf : (crossedCocycleOrbitHom e 1).range.val.toRingHom.FaithfullyFlat) :
    (crossedCocycleOrbitHom e 1).range =
      (CommHopfAlgCat.fixedPointsHopfIdeal fun γ ↦ (ρ γ).asIso.hom).coinvariants := by
  let f := crossedCocycleOrbitHom e 1
  let B := f.range
  have : Module.FaithfullyFlat B G := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  let S := CommAlgCat.of k (G ⊗[B] G)
  let g : WithConv (G →ₐ[k] S) := toConv Algebra.TensorProduct.includeLeft
  let h : WithConv (G →ₐ[k] S) :=
    toConv ((Algebra.TensorProduct.includeRight : G →ₐ[B] G ⊗[B] G).restrictScalars k)
  have he := (Algebra.IsEffective.of_faithfullyFlat B G).eqLocus_includeLeft_includeRight
  have hn := (orbit_fibre_iff e (S := S) g h).mp (by
    apply AlgHom.ext
    intro a
    exact RingHom.mem_eqLocus.mp (he.symm.subset ⟨⟨f a, a, rfl⟩, rfl⟩))
  refine le_antisymm (orbit_range_le_coinvariants e) fun x hx ↦ ?_
  have hx' := HopfIdeal.ofConv_mul_apply_of_mem_coinvariants hx g hn
  rw [mul_inv_cancel_left] at hx'
  obtain ⟨b, hb⟩ := he.subset (RingHom.mem_eqLocus.mpr hx'.symm)
  exact hb ▸ b.property

end TauCeti.CommHopfAlgCat
