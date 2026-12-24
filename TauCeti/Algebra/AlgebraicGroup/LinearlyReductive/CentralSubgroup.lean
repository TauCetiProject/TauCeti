/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cocentral

/-!
# Central subgroups of linearly reductive groups are of multiplicative type

Let `G = Spec H` be a linearly reductive affine group of finite type over a field `k`, and let
`Z` be a central closed subgroup scheme of `G`, cut out by a central Hopf ideal `I`. Then `Z` is
of multiplicative type. In particular the scheme-theoretic center `Z(G)` is of multiplicative
type, and so is `G` itself when it is commutative. No smoothness, reducedness, or connectedness
hypothesis is needed, and the characteristic is arbitrary.

Over an algebraically closed field the proof is the central character argument. The quotient
morphism `H ⟶ H ⧸ I` is cocentral
(`TauCeti.HopfIdeal.IsCentral.map_mkQuotient_comul_eq`), so `Z` acts on every simple
representation of `G` through a character. Since the regular representation of `G` is a sum of
simple subrepresentations, the coordinate ring of `Z` is spanned by characters, that is, by
group-like elements: `Z` is diagonalizable. Over a general field, linear reductivity and
centrality both pass to an algebraic closure, which is where multiplicative type is tested.

A reductive group over a field of characteristic zero is linearly reductive, so its center is of
multiplicative type. In positive characteristic a reductive group is linearly reductive only
when it is a torus, and this file says nothing about the center there.

## Main declarations

* `TauCeti.HopfIdeal.IsCentral.groupLikeSetSpan_quotient_eq_top`: over an algebraically closed
  field, a central closed subgroup of a linearly reductive affine group is diagonalizable.
* `TauCeti.linearlyReductiveCommHopfAlgProperty.multiplicativeType_quotient`: **a central closed
  subgroup of a linearly reductive affine group over a field is of multiplicative type.**
* `TauCeti.linearlyReductiveCommHopfAlgProperty.multiplicativeType_center`: the center of a
  linearly reductive affine group is of multiplicative type.
* `TauCeti.linearlyReductiveCommHopfAlgProperty.multiplicativeType_of_isCocomm`: a commutative
  linearly reductive affine group is of multiplicative type.
* `TauCeti.linearlyReductiveCommHopfAlgProperty.span_groupLike_quotient_centerDefiningIdeal_eq_top`:
  over an algebraically closed field the center is diagonalizable.
* `exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow`, in the same namespace: over an
  algebraically closed field a positive power of every character of the center extends to the group.
* `TauCeti.reductiveCommHopfAlgProperty.multiplicativeType_center`: the center of a reductive
  group over a field of characteristic zero is of multiplicative type.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 12.54, for the commutative case.
* B. Conrad, *Reductive group schemes*, Theorem 3.3.4, for the center of a reductive group.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

namespace HopfIdeal

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{v} k}
  {I : HopfIdeal k H}

/-- **A central closed subgroup of a linearly reductive affine group over an algebraically
closed field is diagonalizable**: its coordinate Hopf algebra is spanned by its group-like
elements. -/
theorem IsCentral.groupLikeSetSpan_quotient_eq_top (hI : I.IsCentral)
    (hH : linearlyReductiveCommHopfAlgProperty k H) :
    Subcoalgebra.groupLikeSetSpan (R := k) (C := CommHopfAlgCat.quotient H I) Set.univ = ⊤ :=
  Coalgebra.IsLinearlyReductive.groupLikeSetSpan_eq_top_of_cocentral
    ((linearlyReductiveCommHopfAlgProperty_iff k H).mp hH)
    (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom hI.map_mkQuotient_comul_eq
    (CommHopfAlgCat.mkQuotient_surjective H I)

end HopfIdeal

namespace linearlyReductiveCommHopfAlgProperty

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **A central closed subgroup of a linearly reductive affine group of finite type over a field
is of multiplicative type**, in every characteristic. -/
theorem multiplicativeType_quotient (hH : linearlyReductiveCommHopfAlgProperty k H.obj)
    {I : HopfIdeal k H.obj} (hI : I.IsCentral) :
    multiplicativeTypeCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I) := by
  let K := AlgebraicClosure k
  -- The base change of the closed subgroup is the closed subgroup of the base change.
  let e : FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := K) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I) ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.quotient H I) :=
    ObjectProperty.isoMk _ (CommHopfAlgCat.quotientBaseChangeIso (K := K) I)
  rw [multiplicativeTypeCommHopfAlgProperty_iff]
  refine (DiagonalizableGroup.groupLikeSpannedProperty K).prop_of_iso e ?_
  rw [DiagonalizableGroup.groupLikeSpannedProperty_iff]
  exact ((CommHopfAlgCat.isCentral_baseChangeHopfIdeal_iff (K := K) I).mpr
    hI).groupLikeSetSpan_quotient_eq_top (hH.baseChange K)

/-- **The center of a linearly reductive affine group of finite type over a field is of
multiplicative type**, in every characteristic. -/
theorem multiplicativeType_center (hH : linearlyReductiveCommHopfAlgProperty k H.obj) :
    multiplicativeTypeCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H.obj)) :=
  hH.multiplicativeType_quotient (CommHopfAlgCat.isCentral_centerDefiningIdeal H.obj)

/-- **A commutative linearly reductive affine group of finite type over a field is of
multiplicative type.** This is the converse of
`TauCeti.multiplicativeTypeCommHopfAlgProperty.linearlyReductive`. -/
theorem multiplicativeType_of_isCocomm [_root_.Coalgebra.IsCocomm k H]
    (hH : linearlyReductiveCommHopfAlgProperty k H.obj) :
    multiplicativeTypeCommHopfAlgProperty k H :=
  (multiplicativeTypeCommHopfAlgProperty k).prop_of_iso
    (FiniteTypeCommHopfAlgCat.quotientBotIso H)
    (hH.multiplicativeType_quotient (HopfIdeal.isCentral_bot_iff_isCocomm.mpr inferInstance))

section IsAlgClosed

variable [IsAlgClosed k] {G : _root_.CommHopfAlgCat.{v} k}

/-- **The center of a linearly reductive affine group over an algebraically closed field is
diagonalizable**: its coordinate algebra is spanned by its characters. -/
theorem span_groupLike_quotient_centerDefiningIdeal_eq_top
    (hG : linearlyReductiveCommHopfAlgProperty k G) :
    Submodule.span k (Set.range (GroupLike.val (R := k)
      (A := CommHopfAlgCat.quotient G (CommHopfAlgCat.centerDefiningIdeal G)))) = ⊤ :=
  Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1
    ((CommHopfAlgCat.isCentral_centerDefiningIdeal G).groupLikeSetSpan_quotient_eq_top hG)

/-- **A positive power of every character of the center of a linearly reductive affine group
extends to the group**, over an algebraically closed field. -/
theorem exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow
    (hG : linearlyReductiveCommHopfAlgProperty k G) (ψ : GroupLike k
      (CommHopfAlgCat.quotient G (CommHopfAlgCat.centerDefiningIdeal G))) :
    ∃ n, 0 < n ∧ ∃ χ : GroupLike k G, (CommHopfAlgCat.mkQuotient G
      (CommHopfAlgCat.centerDefiningIdeal G)).hom.mapGroupLike χ = ψ ^ n :=
  BialgHom.exists_mapGroupLike_eq_pow (CommHopfAlgCat.mkQuotient_surjective G _)
    (by simpa only [CommHopfAlgCat.hom_mkQuotient, HopfIdeal.kerOfSurjective_mkBialgHom] using
      CommHopfAlgCat.isCentral_centerDefiningIdeal G)
    hG.span_groupLike_quotient_centerDefiningIdeal_eq_top ψ

end IsAlgClosed

end linearlyReductiveCommHopfAlgProperty

/-- **The center of a reductive group over a field of characteristic zero is of multiplicative
type.** -/
theorem reductiveCommHopfAlgProperty.multiplicativeType_center {k : Type u} [Field k]
    [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k H) :
    multiplicativeTypeCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (CommHopfAlgCat.centerDefiningIdeal H.obj)) :=
  hH.linearlyReductive.multiplicativeType_center

end TauCeti
