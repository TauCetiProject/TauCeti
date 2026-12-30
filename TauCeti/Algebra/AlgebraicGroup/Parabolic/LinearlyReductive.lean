/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Linearly reductive subgroups containing a Borel subgroup

Let `G` be a reduced affine group of finite type over an algebraically closed field `k` and let
`N` be a closed subgroup, cut out by the Hopf ideal `I`. Write `O(G)^N` for the algebra of
functions on `G` invariant under right translation by `N`.

When `Spec O(G)^N` represents the homogeneous quotient `G/N`, that quotient is affine, and it is
proper exactly when `N` contains a Borel subgroup of `G`. An affine scheme over `k` is proper
exactly when its coordinate algebra is finite-dimensional, so `O(G)^N` is finite-dimensional
exactly when `N` contains a Borel subgroup
(`TauCeti.HopfIdeal.finite_coinvariants_iff_exists_le_isBorelOverAlgClosed`).

If `G` is connected and `N` contains a Borel subgroup, then every `N`-invariant function on `G` is
constant, whether or not `G/N` is affine
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.coinvariants_eq_bot_of_le`): `G/N` is an orbit in a
projective space, it is proper and maps onto `Spec O(G)^N`, so `O(G)^N` is integral over `k`, and it
is a domain. A linearly reductive subgroup with only constant invariant functions is the whole
group. Hence a linearly reductive closed subgroup of a connected group that contains a Borel
subgroup is the whole group
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive`). This applies to a
Borel subgroup that is a torus, tori being linearly reductive.

As everywhere for closed subgroups in Hopf coordinates, the order is reversed: `I ≤ B` says that
the subgroup cut out by `I` contains the subgroup cut out by `B`, and `I = ⊥` says that it is the
whole group.

## Main declarations

* `TauCeti.HopfIdeal.finite_coinvariants_iff_exists_le_isBorelOverAlgClosed`: when the spectrum
  of the invariants represents `G/N`, the invariants are finite-dimensional exactly when `N`
  contains a Borel subgroup.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.coinvariants_eq_bot_of_le`: when `G` is connected and `N`
  contains a Borel subgroup, the invariants are the constants.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive`: a linearly
  reductive closed subgroup of a connected group that contains a Borel subgroup is the whole
  group.
* `TauCeti.HopfIdeal.IsParabolic.eq_bot_of_isLinearlyReductive`: over an arbitrary field, a
  linearly reductive parabolic subgroup of a smooth geometrically connected group is the whole
  group.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* M. Kohls, *A user friendly proof of Nagata's characterization of linearly reductive groups in
  positive characteristics*, Linear Multilinear Algebra 59 (2011), 271--278.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.9 and Chapter 12.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}
  [IsReduced G] {I : HopfIdeal k G}

/-- **An affine homogeneous quotient has finite-dimensional coordinate algebra exactly when the
subgroup contains a Borel subgroup.** Let `G` be a reduced affine group of finite type over an
algebraically closed field `k` and let `I` cut out a closed subgroup `N` such that the spectrum of
the algebra `O(G)^N` of right `N`-invariant functions represents the homogeneous quotient `G/N`.
Then `O(G)^N` is finite-dimensional over `k` exactly when `N` contains a Borel subgroup of `G`. -/
theorem finite_coinvariants_iff_exists_le_isBorelOverAlgClosed
    [IsIso (I.fppfHomogeneousQuotientToCoinvariantsPoints (H := G.obj))] :
    Module.Finite k I.coinvariants ↔
      ∃ B : HopfIdeal k G, IsBorelOverAlgClosed k G B ∧ I ≤ B := by
  -- As a scheme over `Spec k`, the quotient `Spec O(G)^N` has structure morphism `Spec` of the
  -- algebra map `k → O(G)^N`.
  have hstr : ((Spec (CommRingCat.of I.coinvariants)).asOver (Spec (CommRingCat.of k))).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k I.coinvariants)) :=
    (OverClass.asOver_hom _ _).trans specOverSpec_over
  -- The quotient is proper exactly when `N` contains a Borel subgroup, and a morphism of affine
  -- schemes is proper exactly when the ring map is finite. Rewriting by `hstr` leaves the
  -- underlying scheme of the over-object as the source of the morphism, so the last step is
  -- closed by `exact` rather than by a further rewrite.
  rw [← isProper_overHom_iff_exists_le_isBorelOverAlgClosed I
    I.fppfHomogeneousQuotientIsoPointsSheafCoinvariants, hstr]
  exact ((IsProper.SpecMap_iff _).trans RingHom.finite_algebraMap).symm

omit [IsAlgClosed k] in
/-- **Invariant functions of a subgroup containing a Borel subgroup are constant.** Let `N` be a
closed subgroup, cut out by `I`, of a reduced connected affine group `G` of finite type over an
algebraically closed field. If `N` contains a Borel subgroup of `G`, then every function on `G` that
is invariant under right translation by `N` is constant. The quotient `G/N` need not be affine. -/
theorem IsBorelOverAlgClosed.coinvariants_eq_bot_of_le [ConnectedSpace (PrimeSpectrum G)]
    {B : HopfIdeal k G} (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) : I.coinvariants = ⊥ := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k G B).mp hB).1
  -- The coordinate algebra of a reduced connected affine group of finite type over `k` is a domain.
  have : IsDomain G :=
    _root_.CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k G.obj
  -- The quotient `X = G/N` is an orbit in a projective space, and it is proper.
  obtain ⟨V, _, _, _, _, v, hv, ⟨e⟩⟩ := I.exists_fppfHomogeneousQuotient_iso_projectiveOrbitPoints
  have hX : IsProper (Comodule.projectiveOrbitToSpec (H := G) v hv) :=
    hB.isProper_projectiveOrbitToSpec_of_le hIB e
  -- The morphism `q : G → Spec O(G)^N` factors through `p : G → X`, as `p ≫ f`.
  let q := Spec.map (CommRingCat.ofHom I.coinvariants.val.toRingHom)
  let s := Spec.map (CommRingCat.ofHom (algebraMap k I.coinvariants))
  have hq (A : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := G) A)
      (n : CommHopfAlgCat.quotientPointsSubgroup G.obj I A) :=
    I.mapMulEquiv_mul_comp_specMap_coinvariants g n
  let f' := _root_.CommHopfAlgCat.representedQuotientDesc G.obj I e _ hq
  let f : Comodule.projectiveOrbitScheme (H := G) v hv ⟶ Spec (CommRingCat.of I.coinvariants) :=
    f'.left
  have hfs : f ≫ s = Comodule.projectiveOrbitToSpec (H := G) v hv := by
    have h : f ≫ (Spec (CommRingCat.of I.coinvariants) ↘ Spec (CommRingCat.of k)) = _ := Over.w f'
    rwa [specOverSpec_over] at h
  let p : Spec (CommRingCat.of G) ⟶ Comodule.projectiveOrbitScheme (H := G) v hv :=
    (_root_.CommHopfAlgCat.representedQuotientProjection G.obj I e).left
  have hpf : p ≫ f = q :=
    congrArg (·.left) (_root_.CommHopfAlgCat.representedQuotientProjection_comp_desc G.obj I e _ hq)
  -- The morphism `f` is dominant, because `O(G)^N → O(G)` is injective, and it is closed. So it is
  -- surjective, `Spec O(G)^N` is universally closed over `k`, and `O(G)^N` is integral over `k`.
  have hdom : IsDominant q :=
    ⟨PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _ |>.mpr <| by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
      exact bot_le⟩
  have hdom' : IsDominant f := by
    have : IsDominant (p ≫ f) := hpf ▸ hdom
    exact .of_comp p f
  have : UniversallyClosed (f ≫ s) := hfs ▸ hX.toUniversallyClosed
  have huc : UniversallyClosed f := .of_comp_of_isSeparated _ s
  have hsurj : Surjective f :=
    ⟨Set.range_eq_univ.mp (f.isClosedMap.isClosed_range.closure_eq ▸
      hdom'.denseRange.closure_range)⟩
  have hint : (algebraMap k I.coinvariants).IsIntegral :=
    IsIntegralHom.SpecMap_iff.mp <| IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr
      ⟨UniversallyClosed.of_comp_surjective f s, inferInstance⟩
  have : Algebra.IsIntegral k I.coinvariants := ⟨hint⟩
  -- An integral domain extension of an algebraically closed field is trivial.
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (⟨x, hx⟩ : I.coinvariants)
  exact Algebra.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

omit [IsAlgClosed k] in
/-- **A linearly reductive closed subgroup of a connected group that contains a Borel subgroup
is the whole group.** Let `G` be a reduced connected affine group of finite type over an
algebraically closed field, and let `I` cut out a linearly reductive closed subgroup `N` that
contains the Borel subgroup cut out by `B`. Then `I = ⊥`, that is `N = G`.

Taking `I = B`, a Borel subgroup of `G` that is linearly reductive, for instance a torus, is
equal to `G`. Connectedness is needed: the trivial subgroup of a nontrivial finite constant group
is linearly reductive and is a Borel subgroup. -/
theorem IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive
    [ConnectedSpace (PrimeSpectrum G)] {B : HopfIdeal k G} (hB : IsBorelOverAlgClosed k G B)
    (hIB : I ≤ B) (hlr : Coalgebra.IsLinearlyReductive.{u, u, u} k (G ⧸ I.toIdeal)) :
    I = ⊥ := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k G B).mp hB).1
  exact eq_bot_of_coinvariants_eq_bot_of_isLinearlyReductive hlr (hB.coinvariants_eq_bot_of_le hIB)

/-- **A linearly reductive parabolic subgroup is the whole group.** Let `G` be a smooth
geometrically connected affine group over a field `k`, not assumed to be algebraically closed, and
let `P` be a parabolic `k`-subgroup, cut out by `I`. If `P` is linearly reductive, then `P = G`. -/
theorem IsParabolic.eq_bot_of_isLinearlyReductive {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.Smooth k H] (hH : geometricallyConnectedCommHopfAlgProperty k H)
    {I : HopfIdeal k H} (hI : IsParabolic k H I)
    (hlr : Coalgebra.IsLinearlyReductive.{u, u, u} k (H ⧸ I.toIdeal)) : I = ⊥ := by
  let K := AlgebraicClosure k
  let G : FiniteTypeCommHopfAlgCat.{u, u} K := FiniteTypeCommHopfAlgCat.baseChange (K := K)
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  have : Algebra.Smooth K G := Algebra.Smooth.baseChange k H K
  have : IsReduced G := isReduced_of_smooth K G
  have : ConnectedSpace (PrimeSpectrum G) := hH.connectedSpace_algebraicClosureBaseChange
  obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
  refine CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K) ?_
  rw [CommHopfAlgCat.baseChangeHopfIdeal_bot]
  exact hJ.eq_bot_of_le_of_isLinearlyReductive (G := G) hIJ
    (isLinearlyReductive_quotient_baseChangeHopfIdeal I K hlr)

end TauCeti.HopfIdeal
