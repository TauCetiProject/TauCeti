/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.Algebra.AlgebraicGroup.Center.Lie
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Tangent.GroupLike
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
* `eq_zero_of_mem_lieSubalgebra_centerDefiningIdeal`, in the same namespace: over an
  algebraically closed field of characteristic zero the characters of the group separate the Lie
  algebra of the center.
* `TauCeti.reductiveCommHopfAlgProperty.multiplicativeType_center`: the center of a reductive
  group over a field of characteristic zero is of multiplicative type.
* `TauCeti.reductiveCommHopfAlgProperty.eq_zero_of_differential_adjointComodule_eq_zero`: for
  a reductive group over an algebraically closed field of characteristic zero, the adjoint
  representation and the characters are jointly faithful on its Lie algebra.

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

/-- **Characters separate the Lie algebra of the center.** Let `G` be a linearly reductive affine
group over an algebraically closed field of characteristic zero. A tangent vector of the center of
`G` that is killed by the differentials of all characters of `G` is zero. -/
theorem eq_zero_of_mem_lieSubalgebra_centerDefiningIdeal [CharZero k]
    (hG : linearlyReductiveCommHopfAlgProperty k G)
    {d : Derivation k G (Bialgebra.CounitAlgebra k G k)}
    (hd : d ∈ (CommHopfAlgCat.centerDefiningIdeal G).lieSubalgebra (B := k))
    (h : ∀ χ : GroupLike k G, d χ.val = 0) : d = 0 := by
  rw [HopfIdeal.lieSubalgebra_eq_range, LieHom.mem_range] at hd
  obtain ⟨d, rfl⟩ := hd
  suffices d = 0 by rw [this, map_zero]
  -- The coordinate algebra of the center is spanned by its characters `ψ`.
  refine Derivation.ext fun a ↦ ?_
  have ha : a ∈ Submodule.span k (Set.range (GroupLike.val (R := k)
      (A := CommHopfAlgCat.quotient G (CommHopfAlgCat.centerDefiningIdeal G)))) :=
    hG.span_groupLike_quotient_centerDefiningIdeal_eq_top ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ hψ =>
    obtain ⟨ψ, rfl⟩ := hψ
    -- Some power `ψ ^ n` with `0 < n` extends to `G`, and `d (ψ ^ n) = n * d ψ`.
    obtain ⟨n, hn, χ, hχ⟩ := hG.exists_mapGroupLike_mkQuotient_centerDefiningIdeal_eq_pow ψ
    have h0 : d (ψ.val ^ n) = 0 := by
      apply (Bialgebra.CounitAlgebra.algEquivSelf k _ k).injective
      have hd := congrArg (Bialgebra.CounitAlgebra.algEquivSelf k G k) (h χ)
      rw [HopfIdeal.quotientLieHom_apply, algEquivSelf_derivationComp_apply] at hd
      rw [← GroupLike.val_pow, ← hχ, BialgHom.val_mapGroupLike]
      simpa only [CommHopfAlgCat.hom_mkQuotient, BialgHom.coe_toAlgHom, map_zero] using hd
    rw [d.apply_pow_of_isGroupLikeElem ψ.isGroupLikeElem_val, ← Nat.cast_smul_eq_nsmul k] at h0
    simpa using (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 hn.ne')).1 h0
  | zero => simp
  | add x y _ _ hx hy => simpa using congrArg₂ (· + ·) hx hy
  | smul c x _ hx => simpa using congrArg (c • ·) hx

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

attribute [local instance] Derivation.adjointComodule in
/-- **The adjoint representation and the characters are jointly faithful on the Lie algebra** of a
reductive group over an algebraically closed field of characteristic zero: a tangent vector that
acts by zero in the adjoint representation, and is killed by the differentials of all characters of
the group, is zero. -/
theorem reductiveCommHopfAlgProperty.eq_zero_of_differential_adjointComodule_eq_zero {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k H) {d : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hAd : Comodule.differential (R := k) (H := H)
      (M := Module.Dual k (Bialgebra.CotangentSpace k H)) d = 0)
    (h : ∀ χ : GroupLike k H, d χ.val = 0) : d = 0 := by
  -- The first condition says that `d` is central, that is, a tangent vector of the center.
  refine hH.linearlyReductive.eq_zero_of_mem_lieSubalgebra_centerDefiningIdeal ?_ h
  rw [FiniteTypeCommHopfAlgCat.lieSubalgebra_centerDefiningIdeal_eq_center
    hH.geometricallyConnected, LieIdeal.mem_toLieSubalgebra, LieModule.mem_maxTrivSubmodule]
  intro e
  let c := Derivation.cotangentDualLieEquiv (R := k) (H := H)
  have h0 := LinearMap.congr_fun hAd (c.symm e)
  rw [Derivation.differential_adjointComodule, LinearMap.zero_apply, ← LieEquiv.map_lie,
    ← lie_skew, map_neg, neg_eq_zero] at h0
  exact (map_eq_zero_iff _ c.symm.injective).1 h0

end TauCeti
