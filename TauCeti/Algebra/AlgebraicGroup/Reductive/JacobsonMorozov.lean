/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.AlgebraicGroup.Center.Lie
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Exponential
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.MultiplicativeType
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# The Jacobson–Morozov theorem for reductive groups

Let `G` be a connected reductive group over a field `k` of characteristic zero, not necessarily
algebraically closed. A tangent vector `e` of `G` at the identity is called nilpotent here if its
left-invariant derivation is locally nilpotent on the coordinate ring; these are the derivatives at
`0` of the homomorphisms `𝔾ₐ → G`. The **Jacobson–Morozov theorem** says that the nonzero nilpotent
tangent vectors are exactly the nilpositive elements `e` of the `sl₂` triples `(h, e, f)` in
`Lie(G)`. On points it says that the unipotent points of `G(k)` are exactly the images of the matrix
`1 + E₀₁` under the homomorphisms `SL₂ → G` over `k`.

The Lie algebra of `G` is the direct sum of its centre and its derived ideal, and the theorem for
Lie algebras applies to the derived ideal. So the point is that a nilpotent `e` has no central
component. Write `e = z + y` with `z` central and `y` in the derived ideal. Then `ad y` is
nilpotent, so `y` is part of a triple and hence nilpotent, and so is `z = e - y`, because `z`
commutes with `y`. But `z` is a tangent vector of the centre of `G`, a group of multiplicative type,
which has no nonzero nilpotent tangent vectors.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.exists_isSl2Triple_iff`: the theorem for tangent vectors.
* `TauCeti.reductiveCommHopfAlgProperty.isUnipotentPoint_iff_exists_mapDomain_eq`: the theorem for
  points.

## References

* N. Jacobson, *Lie Algebras*, Interscience, 1962, Chapter III, §11.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §7.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 14 and 21.
-/

public section

open WithConv

universe u

namespace TauCeti.reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The Jacobson–Morozov theorem for a reductive group.** In the Lie algebra of a reductive group
over a field of characteristic zero, the nilpositive elements `e` of `sl₂` triples `(h, e, f)` are
exactly the nonzero elements whose left-invariant derivation is locally nilpotent. -/
theorem exists_isSl2Triple_iff (hH : reductiveCommHopfAlgProperty k H)
    {e : Derivation k H (Bialgebra.CounitAlgebra k H k)} :
    (∃ h f, IsSl2Triple h e f) ↔
      (∀ x, ∃ n, (Bialgebra.leftInvariantDerivation e)^[n] x = 0) ∧ e ≠ 0 := by
  refine ⟨fun ⟨h, f, t⟩ ↦
    ⟨t.exists_iterate_leftInvariantDerivation_e_eq_zero, t.e_ne_zero⟩, fun ⟨hn, h0⟩ ↦ ?_⟩
  have := hH.hasCentralRadical_lieAlgebra
  obtain ⟨z, hz, y, hy, hyn, rfl⟩ := isNilpotent_ad_iff_exists_mem_center_add.1
    (Derivation.isNilpotent_ad_of_forall_exists_iterate_leftInvariantDerivation_eq_zero hn)
  have hyt (hy0 : y ≠ 0) : ∃ h f, IsSl2Triple h y f :=
    (exists_isSl2Triple_iff_mem_derivedSeries (K := k)).2 ⟨hy, hyn, hy0⟩
  have hyn' : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation y)^[n] x = 0 := by
    obtain rfl | hy0 := eq_or_ne y 0
    · exact fun x ↦ ⟨1, by simp⟩
    · obtain ⟨h, f, t⟩ := hyt hy0
      exact t.exists_iterate_leftInvariantDerivation_e_eq_zero
  -- The central component `z = (z + y) - y` is nilpotent, because `z` and `y` commute.
  have hzn : ∀ x, ∃ n, (Bialgebra.leftInvariantDerivation z)^[n] x = 0 := by
    rw [← add_neg_cancel_right z y]
    refine Bialgebra.exists_iterate_leftInvariantDerivation_add_eq_zero
      (Bialgebra.commute_leftInvariantDerivation_iff.2 ?_) hn
      (Bialgebra.exists_iterate_leftInvariantDerivation_neg_eq_zero hyn')
    have hyz : ⁅y, z⁆ = 0 := (LieModule.mem_maxTrivSubmodule k _ _ _).1 hz y
    rw [lie_neg, add_lie, lie_self, add_zero, ← lie_skew, hyz, neg_zero, neg_zero]
  -- It is tangent to the centre of `G`, a group of multiplicative type, so it is `0`.
  have hz0 : z = 0 := by
    rw [← LieIdeal.mem_toLieSubalgebra,
      ← FiniteTypeCommHopfAlgCat.lieSubalgebra_centerDefiningIdeal_eq_center
        hH.geometricallyConnected, HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range] at hz
    obtain ⟨d, rfl⟩ := hz
    rw [HopfIdeal.quotientLieHom_apply] at hzn
    rw [hH.multiplicativeType_center.eq_zero_of_forall_exists_iterate_eq_zero (d := d)
      (BialgHom.exists_iterate_leftInvariantDerivation_eq_zero_of_surjective _
        Ideal.Quotient.mk_surjective d hzn), map_zero]
  subst hz0
  simpa using hyt (by simpa using h0)

/-- **The Jacobson–Morozov theorem for points of a reductive group.** A rational point `u` of a
reductive group `G` over a field of characteristic zero is unipotent exactly when there is a
homomorphism `φ : SL₂ → G` over that field with `φ(1 + E₀₁) = u`. -/
theorem isUnipotentPoint_iff_exists_mapDomain_eq (hH : reductiveCommHopfAlgProperty k H)
    {u : WithConv (H →ₐ[k] k)} :
    HopfAlgebra.IsUnipotentPoint u ↔
      ∃ φ : H →ₐc[k] SpecialLinear.coordinateHopfAlgebra k 2,
        φ.mapDomain ((SpecialLinear.pointsMulEquiv (A := k) k 2).symm
          (Matrix.SpecialLinearGroup.transvection zero_ne_one (1 : k))) = u := by
  rw [SpecialLinear.pointsMulEquiv_symm_transvection (R := k) zero_ne_one (1 : k)]
  constructor
  swap
  · rintro ⟨φ, rfl⟩
    exact (SpecialLinear.isUnipotentPoint_rootSubgroupPoints (R := k) zero_ne_one _).mapDomain φ
  intro hu
  obtain ⟨ψ, rfl⟩ := hu.existsUnique_mapDomain_gaPointsMulEquiv_symm_one_eq.exists
  -- It suffices to factor `ψ : 𝔾ₐ → G` through the upper root subgroup of `SL₂`.
  suffices ∃ φ : H →ₐc[k] SpecialLinear.coordinateHopfAlgebra k 2,
      (SpecialLinear.rootSubgroupCoordinateMap zero_ne_one).hom.comp φ = ψ by
    obtain ⟨φ, rfl⟩ := this
    exact ⟨φ, by rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      SpecialLinear.mapDomain_rootSubgroupCoordinateMap]⟩
  let : Algebra ℚ H := Algebra.compHom H (algebraMap ℚ k)
  obtain h0 | h0 :=
    eq_or_ne (derivationComp ψ (AdditiveGroup.gaTangentLinearEquiv.symm (1 : k))) 0
  · -- If `ψ` has derivative `0`, it is trivial, and so is `φ`.
    refine ⟨(Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H),
      BialgHom.derivationComp_gaTangentLinearEquiv_symm_one_injective ?_⟩
    beta_reduce
    rw [h0, BialgHom.comp_unitBialgHom_comp_counitBialgHom,
      derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_apply]
  · obtain ⟨h, f, t⟩ := hH.exists_isSl2Triple_iff.2
      ⟨ψ.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _
        (AdditiveGroup.exists_iterate_leftInvariantDerivation_eq_zero _), h0⟩
    exact ⟨t.sl2CoordinateMap.hom,
      BialgHom.derivationComp_gaTangentLinearEquiv_symm_one_injective
        t.derivationComp_sl2CoordinateMap_rootSubgroup_zero_one⟩

end TauCeti.reductiveCommHopfAlgProperty
