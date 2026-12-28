/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Conjugacy
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.PseudoReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate

/-!
# Conjugacy of Levi subgroups

Let `G` be a connected affine group of finite type over a field `k` of characteristic zero, with
unipotent radical `U`. A Levi subgroup of `G` is a complement `L` of `U`: a closed subgroup that
maps isomorphically onto `G ⧸ U`, in the sense of `TauCeti.HopfIdeal.IsComplement`. The quotient
`G ⧸ U` is reductive, so `L` is linearly reductive. This file deduces from
`TauCeti.HopfIdeal.IsComplement.exists_eq_conjugate` that `U(k)` acts transitively on the set of
Levi subgroups of `G`, and that for a Levi subgroup `L` this set is in bijection with
`U(k) ⧸ C_U(L)(k)`. The field `k` need not be algebraically closed.

By `TauCeti.HopfIdeal.IsComplement.exists_conjugate_le`, for `N = U`, every linearly reductive
closed subgroup of `G` is contained in a conjugate of `L`.

## Main declarations

In the `TauCeti.FiniteTypeCommHopfAlgCat` namespace:

* `linearlyReductive_quotient_of_isComplement_unipotentRadical`: Levi subgroups are linearly
  reductive.
* `exists_eq_conjugate_of_isComplement_unipotentRadical`: Levi subgroups are conjugate by a rational
  point of the unipotent radical.
* `leviSubgroupsEquiv`: the bijection of the set of Levi subgroups with `U(k) ⧸ C_U(L)(k)`.

## References

* G. D. Mostow, *Fully reducible subgroups of algebraic groups*, Amer. J. Math. 78 (1956), 200–221.
* G. J. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  937–964.
-/

public section

open CategoryTheory

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k] [CharZero k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  {J J' : HopfIdeal k G}

/-- **Levi subgroups are linearly reductive**: over a field of characteristic zero, a complement of
the unipotent radical of a connected group is isomorphic to the quotient by the unipotent radical,
which is reductive. -/
theorem linearlyReductive_quotient_of_isComplement_unipotentRadical
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hJ : (unipotentRadicalDefiningIdeal G).IsComplement J) :
    linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj J) := by
  have : Algebra.Smooth k G :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k G.obj)
  have hN := isNormal_unipotentRadicalDefiningIdeal G
  have := (HopfIdeal.isComplement_iff_isIso hN).mp hJ
  exact (linearlyReductiveCommHopfAlgProperty k).prop_of_iso
    (asIso (CommHopfAlgCat.coinvariantsι hN ≫ CommHopfAlgCat.mkQuotient G.obj J))
    (reductive_coinvariants_unipotentRadical G hG).linearlyReductive

/-- **Levi subgroups are conjugate by rational points of the unipotent radical**, for a connected
affine group `G` of finite type over a field `k` of characteristic zero: if `L` and `L'` are
complements of the unipotent radical `U`, then `L' = y L y⁻¹` for some `y` in `U(k)`. -/
theorem exists_eq_conjugate_of_isComplement_unipotentRadical
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hJ : (unipotentRadicalDefiningIdeal G).IsComplement J)
    (hJ' : (unipotentRadicalDefiningIdeal G).IsComplement J') :
    ∃ y ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
        (CommAlgCat.of k k), J' = J.conjugate y :=
  hJ.exists_eq_conjugate hJ' (isNormal_unipotentRadicalDefiningIdeal G)
    (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G).unipotent
    (linearlyReductive_quotient_of_isComplement_unipotentRadical hG hJ)

/-- **The set of Levi subgroups.** For a connected affine group `G` of finite type over a field `k`
of characteristic zero, with unipotent radical `U` and a Levi subgroup `L`, the Levi subgroups of
`G` are in bijection with the cosets in `U(k)` of the group of rational points of `U` centralizing
`L`. The coset of `y` corresponds to `y L y⁻¹`. -/
noncomputable def leviSubgroupsEquiv
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hJ : (unipotentRadicalDefiningIdeal G).IsComplement J) :
    {J' : HopfIdeal k G // (unipotentRadicalDefiningIdeal G).IsComplement J'} ≃
      CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
          (CommAlgCat.of k k) ⧸
        J.centralizerPoints.subgroupOf
          (CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
            (CommAlgCat.of k k)) :=
  hJ.complementsEquiv (isNormal_unipotentRadicalDefiningIdeal G)
    (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G).unipotent
    (linearlyReductive_quotient_of_isComplement_unipotentRadical hG hJ)

/-- The coset of a rational point `y` of the unipotent radical corresponds to the Levi subgroup
`y L y⁻¹`. -/
@[simp]
theorem coe_leviSubgroupsEquiv_symm_mk
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hJ : (unipotentRadicalDefiningIdeal G).IsComplement J)
    (y : CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
      (CommAlgCat.of k k)) :
    ((leviSubgroupsEquiv hG hJ).symm (QuotientGroup.mk y) : HopfIdeal k G) = J.conjugate y :=
  hJ.coe_complementsEquiv_symm_mk ..

/-- A Levi subgroup corresponds to the coset of a rational point `y` of the unipotent radical
exactly when it is `y L y⁻¹`. -/
theorem leviSubgroupsEquiv_eq_mk_iff
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj)
    (hJ : (unipotentRadicalDefiningIdeal G).IsComplement J)
    (K : {J' : HopfIdeal k G // (unipotentRadicalDefiningIdeal G).IsComplement J'})
    (y : CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
      (CommAlgCat.of k k)) :
    leviSubgroupsEquiv hG hJ K = QuotientGroup.mk y ↔ (K : HopfIdeal k G) = J.conjugate y :=
  hJ.complementsEquiv_eq_mk_iff ..

end TauCeti.FiniteTypeCommHopfAlgCat
