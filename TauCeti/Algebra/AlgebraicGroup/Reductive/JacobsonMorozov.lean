/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.Lie
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.CentralSubgroup
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Exponential
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Unipotent
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Nilpotence
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Reductive.JacobsonMorozov

/-!
# The Jacobson–Morozov theorem for reductive groups

Let `G` be a reductive affine group over a field of characteristic zero. A tangent vector `N` at the
identity is *nilpotent* when its left-invariant derivation of the
coordinate ring is locally nilpotent; equivalently `N` acts nilpotently on every finite-dimensional
representation of `G`. This file shows that the nonzero nilpotent `N` are exactly the nilpositive
elements of the `sl₂` triples in `Lie(G)`.

That a nonzero nilpotent `N` belongs to a triple does not follow from `ad`-nilpotence of `N`: a
central element is `ad`-nilpotent, but it is nilpotent only if it is zero.
Indeed, over an algebraic closure the characters of `G` separate the
Lie algebra of its centre, and the differential of a character is zero on a nilpotent vector; and a
tangent vector is zero if its extension to an algebraic closure is. In general `ad N` is nilpotent,
so `N = z + y` with `z` central and `y` an `ad`-nilpotent element of the semisimple Lie algebra
`[Lie(G), Lie(G)]`. The element `y` is nilpotent by the Jacobson–Morozov theorem for semisimple Lie
algebras, hence so is `z = N - y`, and so `z = 0`.

On points the theorem says that the unipotent elements of `G(k)` are exactly the images of the
matrix `1 + E₀₁` under the homomorphisms `SL₂ → G` over `k`. The field `k` need not be algebraically
closed.

The theorem for tangent vectors also applies to groups that are not reductive or not connected: it
is enough that `N` is tangent to a reductive closed subgroup. For an L-group, whose dual group has
the same Lie algebra, this is no condition on `N`.

## Main results

* `TauCeti.reductiveCommHopfAlgProperty.eq_zero_of_mem_center`: a nilpotent tangent vector in the
  centre of `Lie(G)` is zero.
* `TauCeti.reductiveCommHopfAlgProperty.eq_zero_or_exists_isSl2Triple`: a nilpotent tangent vector
  is zero or the nilpositive element of an `sl₂` triple.
* `TauCeti.reductiveCommHopfAlgProperty.exists_isSl2Triple_iff`: the nilpositive elements of `sl₂`
  triples are exactly the nonzero nilpotent tangent vectors.
* `TauCeti.HopfIdeal.eq_zero_or_exists_isSl2Triple`: a nilpotent tangent vector of an affine group
  is zero or the nilpositive element of an `sl₂` triple if it is tangent to a reductive closed
  subgroup.
* `TauCeti.reductiveCommHopfAlgProperty.isUnipotentPoint_iff_exists_mapDomain_eq`: the theorem for
  points.

## References

* N. Jacobson, *Lie Algebras*, Interscience, 1962, Chapter III, §11.
* A. Borel, *Linear Algebraic Groups* (2nd ed.), Springer GTM 126, §7, §11.21 and §14.2.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §3.3.
* J. S. Milne, *Algebraic Groups* (2017), Chapters 14 and 21.
-/

public section

open TauCeti.Bialgebra WithConv

universe u

namespace TauCeti

variable {k : Type u} [Field k] [CharZero k]

namespace reductiveCommHopfAlgProperty

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {N : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **Nilpotent central tangent vectors vanish.** In the Lie algebra of a reductive group, a central
element whose left-invariant derivation is locally nilpotent is zero. -/
theorem eq_zero_of_mem_center (hH : reductiveCommHopfAlgProperty k H)
    (hN : ∀ x, ∃ n, (leftInvariantDerivation N)^[n] x = 0)
    (hc : N ∈ LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))) : N = 0 := by
  let K := AlgebraicClosure k
  -- It suffices that the extension of `N` to `K` is zero.
  let φ : k →ₐ[k] K := Algebra.ofId k K
  suffices h : tangentBaseChangeLieEquiv (Derivation.mapValue φ N) = 0 by
    rw [EmbeddingLike.map_eq_zero_iff, ← Derivation.mapValueLinear_toLinearMap] at h
    exact Derivation.mapValueLinear_injective (FaithfulSMul.algebraMap_injective k K)
      (h.trans (map_zero _).symm)
  refine (hH.linearlyReductive.baseChange K).eq_zero_of_mem_lieSubalgebra_centerDefiningIdeal
    ?_ fun χ ↦ (CounitAlgebra.algEquivSelf K _ K).injective ?_
  · -- `N` is tangent to the centre of `G`, whose base change is the centre of `G_K`.
    rw [← LieIdeal.mem_toLieSubalgebra,
      ← FiniteTypeCommHopfAlgCat.lieSubalgebra_centerDefiningIdeal_eq_center
        hH.geometricallyConnected] at hc
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_centerDefiningIdeal]
    exact (CommHopfAlgCat.tangentBaseChangeLieEquiv_mem_lieSubalgebra_baseChangeHopfIdeal_iff
      _ _).2 (HopfIdeal.mapValue_mem_lieSubalgebra _ φ hc)
  · -- The extension of `N` is nilpotent, so the differentials of all characters vanish on it.
    rw [map_zero]
    refine ((exists_iterate_leftInvariantDerivation_eq_zero_iff_of_isGroupLikeElem _
      χ.isGroupLikeElem_val).1 ?_).eq_zero
    rw [leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue]
    exact Derivation.exists_iterate_baseChange_eq_zero hN _

/-- **The Jacobson–Morozov theorem for a reductive group.** A tangent vector at the identity of a
reductive group whose left-invariant derivation is locally nilpotent is zero or the nilpositive
element of an `sl₂` triple in the Lie algebra. -/
theorem eq_zero_or_exists_isSl2Triple (hH : reductiveCommHopfAlgProperty k H)
    (hN : ∀ x, ∃ n, (leftInvariantDerivation N)^[n] x = 0) :
    N = 0 ∨ ∃ h f, IsSl2Triple h N f := by
  have := hH.hasCentralRadical_lieAlgebra
  obtain ⟨z, hz, y, hy, hyn, rfl⟩ := isNilpotent_ad_iff_exists_mem_center_add.1
    (Derivation.isNilpotent_ad_of_forall_exists_iterate_leftInvariantDerivation_eq_zero hN)
  by_cases hy0 : y = 0
  · subst hy0
    rw [add_zero] at hN ⊢
    exact .inl (hH.eq_zero_of_mem_center hN hz)
  obtain ⟨h, f, t⟩ := exists_isSl2Triple_iff_mem_derivedSeries.2 ⟨hy, hyn, hy0⟩
  -- Hence `y` is nilpotent, and so is the central element `z`.
  have hyz : ⁅z + y, -y⁆ = 0 := by
    rw [lie_neg, add_lie, lie_self, add_zero, ← lie_skew, hz y, neg_zero, neg_zero]
  have hz0 : z = 0 := by
    refine hH.eq_zero_of_mem_center ?_ hz
    simpa only [add_neg_cancel_right] using exists_iterate_leftInvariantDerivation_add_eq_zero
      (commute_leftInvariantDerivation_iff.2 hyz) hN
      (exists_iterate_leftInvariantDerivation_neg_eq_zero
        t.exists_iterate_leftInvariantDerivation_e_eq_zero)
  exact .inr ⟨h, f, by rwa [hz0, zero_add]⟩

/-- **The Jacobson–Morozov theorem for a reductive group**, as an equivalence. In the Lie algebra of
a reductive group over a field of characteristic zero, the nilpositive elements of `sl₂` triples are
exactly the nonzero elements whose left-invariant derivation is locally nilpotent. -/
theorem exists_isSl2Triple_iff (hH : reductiveCommHopfAlgProperty k H) :
    (∃ h f, IsSl2Triple h N f) ↔
      (∀ x, ∃ n, (leftInvariantDerivation N)^[n] x = 0) ∧ N ≠ 0 :=
  ⟨fun ⟨_, _, t⟩ ↦ ⟨t.exists_iterate_leftInvariantDerivation_e_eq_zero, t.e_ne_zero⟩,
    fun ⟨hN, h0⟩ ↦ (hH.eq_zero_or_exists_isSl2Triple hN).resolve_left h0⟩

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
      ⟨ψ.exists_iterate_leftInvariantDerivation_derivationComp_symmetricAlgebra_eq_zero _, h0⟩
    exact ⟨t.sl2CoordinateMap.hom,
      BialgHom.derivationComp_gaTangentLinearEquiv_symm_one_injective
        t.derivationComp_sl2CoordinateMap_rootSubgroup_zero_one⟩

end reductiveCommHopfAlgProperty

/-- **The Jacobson–Morozov theorem for a vector tangent to a reductive closed subgroup.** Let `J`
define a reductive closed subgroup of an affine group `G`, and let `N` be a tangent vector at the
identity of `G` that lies in the Lie algebra of the subgroup. If the left-invariant derivation of
`N` is locally nilpotent, then `N` is zero or the nilpositive element of an `sl₂` triple in
`Lie(G)`. If the subgroup has the full Lie algebra, such as the dual group in an L-group, this
applies to every such `N`. -/
theorem HopfIdeal.eq_zero_or_exists_isSl2Triple {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {J : HopfIdeal k H}
    (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    {N : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hNJ : N ∈ J.lieSubalgebra (B := k))
    (hN : ∀ x, ∃ n, (leftInvariantDerivation N)^[n] x = 0) :
    N = 0 ∨ ∃ h f, IsSl2Triple h N f := by
  obtain ⟨d, rfl⟩ := (HopfIdeal.lieSubalgebra_eq_range (B := k) J ▸ hNJ :)
  -- Nilpotence restricts to the closed subgroup.
  have hd := BialgHom.exists_iterate_leftInvariantDerivation_eq_zero_of_surjective
    (Bialgebra.Quotient.mkBialgHom J.toIdeal) Ideal.Quotient.mk_surjective d
    (J.quotientLieHom_apply (B := k) d ▸ hN)
  refine (hJ.eq_zero_or_exists_isSl2Triple hd).imp (fun h ↦ by rw [h, map_zero]) ?_
  rintro ⟨h, f, t⟩
  exact ⟨_, _, t.map (J.quotientLieHom (B := k)) fun h0 ↦
    t.h_ne_zero (J.quotientLieHom_injective (h0.trans (map_zero _).symm))⟩

end TauCeti
