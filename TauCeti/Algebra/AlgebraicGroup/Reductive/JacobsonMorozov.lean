/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SeparablyClosed
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.LieContainment
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Reductive
import TauCeti.Algebra.AlgebraicGroup.Tangent.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Exponential
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Reductive.JacobsonMorozov

/-!
# The Jacobson–Morozov theorem in the Lie algebra of a reductive group

Let `G` be a reductive affine group over an algebraically closed field of characteristic zero. A
tangent vector `N` at the identity is *nilpotent* when its left-invariant derivation of the
coordinate ring is locally nilpotent; equivalently `N` acts nilpotently on every finite-dimensional
representation of `G`. This file shows that a nonzero nilpotent `N` is the nilpositive element of an
`sl₂` triple in `Lie(G)`.

This does not follow from `ad`-nilpotence of `N`: a central element is `ad`-nilpotent, but it is
nilpotent only if it is zero, because the connected centre of `G` is a torus. In general `ad N` is
nilpotent, so `N = z + y` with `z` central and `y` an `ad`-nilpotent element of the semisimple Lie
algebra `[Lie(G), Lie(G)]`. The element `y` is nilpotent by the Jacobson–Morozov theorem for
semisimple Lie algebras, hence so is `z = N - y`, and so `z = 0`.

The theorem also applies to disconnected groups, such as L-groups: it is enough that `G` has a
reductive closed subgroup with the same Lie algebra.

## Main results

* `IsSl2Triple.exists_iterate_leftInvariantDerivation_e_eq_zero`: the nilpositive element of an
  `sl₂` triple in the Lie algebra of any affine group is nilpotent.
* `TauCeti.reductiveCommHopfAlgProperty.eq_zero_of_mem_center`: a nilpotent tangent vector in the
  centre of `Lie(G)` is zero.
* `TauCeti.reductiveCommHopfAlgProperty.eq_zero_or_exists_isSl2Triple`: a nilpotent tangent vector
  is zero or the nilpositive element of an `sl₂` triple.
* `TauCeti.HopfIdeal.eq_zero_or_exists_isSl2Triple`: the same for a group with a reductive closed
  subgroup that has the full Lie algebra.

## References

* N. Jacobson, *Lie Algebras*, Interscience, 1962, Chapter III, §11.
* A. Borel, *Linear Algebraic Groups* (2nd ed.), Springer GTM 126, §11.21 and §14.2.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §3.3.
-/

public section

open TauCeti.Bialgebra

universe u

namespace TauCeti

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
/-- Local nilpotence of the left-invariant derivation restricts to a closed subgroup. -/
private theorem exists_iterate_eq_zero_of_quotientLieHom {H : Type u} [CommRing H]
    [HopfAlgebra k H] (J : HopfIdeal k H)
    (d : Derivation k (H ⧸ J.toIdeal) (Bialgebra.CounitAlgebra k (H ⧸ J.toIdeal) k))
    (hd : ∀ x, ∃ n, (leftInvariantDerivation (J.quotientLieHom (B := k) d))^[n] x = 0) :
    ∀ x, ∃ n, (leftInvariantDerivation d)^[n] x = 0 :=
  BialgHom.exists_iterate_leftInvariantDerivation_eq_zero_of_surjective
    (Bialgebra.Quotient.mkBialgHom J.toIdeal) Ideal.Quotient.mk_surjective d <| by
      simpa only [HopfIdeal.quotientLieHom_apply] using hd

omit [IsAlgClosed k] in
/-- The nilpositive element of an `sl₂` triple in the Lie algebra of an affine group has a locally
nilpotent left-invariant derivation. -/
theorem _root_.IsSl2Triple.exists_iterate_leftInvariantDerivation_e_eq_zero {H : Type*} [CommRing H]
    [HopfAlgebra k H] {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (t : IsSl2Triple h e f) (x : H) : ∃ n, (leftInvariantDerivation e)^[n] x = 0 := by
  let E := (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm
  have t' := t.mapLieEquiv E
  have hE := exists_iterate_leftInvariantDerivation_eq_zero_of_mem_ker_inf_range (e := E e)
    (y := E e) ⟨by simp, -((2 : k)⁻¹ • E h), ?_⟩ x
  · simpa only [E, LieEquiv.apply_symm_apply] using hE
  · rw [LieAlgebra.ad_apply, lie_neg, lie_skew, smul_lie, t'.lie_h_e_nsmul,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero, one_smul]

namespace reductiveCommHopfAlgProperty

variable {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {N : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **Nilpotent central tangent vectors vanish.** In the Lie algebra of a reductive group, a central
element whose left-invariant derivation is locally nilpotent is zero. -/
theorem eq_zero_of_mem_center (hH : reductiveCommHopfAlgProperty k H)
    (hN : ∀ x, ∃ n, (leftInvariantDerivation N)^[n] x = 0)
    (hc : N ∈ LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))) : N = 0 := by
  have := hH.geometricallyConnected.connectedSpace
  have := hH.hasCentralRadical_lieAlgebra
  let I := FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H
  -- The centre is the Lie algebra of the solvable radical, which is a torus.
  rw [← LieAlgebra.radical_eq_center,
    ← FiniteTypeCommHopfAlgCat.lieIdeal_solvableRadicalDefiningIdeal_eq_radical H,
    HopfIdeal.IsNormal.mem_lieIdeal_iff, ← HopfIdeal.mem_lieSubalgebra_iff] at hc
  obtain ⟨d, rfl⟩ := (HopfIdeal.lieSubalgebra_eq_range (B := k) I ▸ hc :)
  have hspan := (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top (R := k)
    (C := H ⧸ I.toIdeal)).mp <| (DiagonalizableGroup.groupLikeSpannedProperty_iff k _).mp
      (hH.torus_solvableRadical.multiplicativeType k _).groupLikeSpanned
  have hd : d = 0 := eq_zero_of_forall_exists_iterate_leftInvariantDerivation_eq_zero hspan
    (exists_iterate_eq_zero_of_quotientLieHom I d hN)
  rw [hd, map_zero]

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

end reductiveCommHopfAlgProperty

/-- **The Jacobson–Morozov theorem for a group with reductive identity component.** Let `J` be a
reductive closed subgroup of an affine group `G` with the full Lie algebra, such as the dual group
in an L-group. A tangent vector at the identity of `G` whose left-invariant derivation is locally
nilpotent is zero or the nilpositive element of an `sl₂` triple in the Lie algebra. -/
theorem HopfIdeal.eq_zero_or_exists_isSl2Triple {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    {J : HopfIdeal k H}
    (hJ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H J))
    (hlie : J.lieSubalgebra (B := k) = ⊤) {N : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hN : ∀ x, ∃ n, (leftInvariantDerivation N)^[n] x = 0) :
    N = 0 ∨ ∃ h f, IsSl2Triple h N f := by
  obtain ⟨d, rfl⟩ : N ∈ (J.quotientLieHom (B := k)).range := by
    rw [← HopfIdeal.lieSubalgebra_eq_range, hlie]
    exact LieSubalgebra.mem_top _
  have hd := exists_iterate_eq_zero_of_quotientLieHom J d hN
  refine (hJ.eq_zero_or_exists_isSl2Triple hd).imp (fun h ↦ by rw [h, map_zero]) ?_
  rintro ⟨h, f, t⟩
  exact ⟨_, _, t.map (J.quotientLieHom (B := k)) fun h0 ↦
    t.h_ne_zero (J.quotientLieHom_injective (h0.trans (map_zero _).symm))⟩

end TauCeti
