/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Normal
import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Constant
import TauCeti.Algebra.AlgebraicGroup.Parabolic.ProjectiveOrbit
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Linearly reductive and normal subgroups containing a Borel subgroup

Let `G` be a reduced affine group of finite type over an algebraically closed field `k` and let
`N` be a closed subgroup, cut out by the Hopf ideal `I`. Write `O(G)^N` for the algebra of
functions on `G` invariant under right translation by `N`.

When `Spec O(G)^N` represents the homogeneous quotient `G/N`, that quotient is affine, and it is
proper exactly when `N` contains a Borel subgroup of `G`. An affine scheme over `k` is proper
exactly when its coordinate algebra is finite-dimensional, so `O(G)^N` is finite-dimensional
exactly when `N` contains a Borel subgroup
(`TauCeti.HopfIdeal.finite_coinvariants_iff_exists_le_isBorelOverAlgClosed`).

If moreover `G` is connected, its coordinate algebra is a domain, so a finite-dimensional algebra of
invariant functions consists of the constants. The quotient by a linearly reductive or a normal
subgroup `N` is of the above kind, and such a subgroup with only constant invariant functions is
the whole group. Hence a linearly reductive or normal closed subgroup of a connected group that
contains a Borel subgroup is the whole group
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive`,
`TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isNormal`). The first statement applies to
a Borel subgroup that is a torus, tori being linearly reductive.

As everywhere for closed subgroups in Hopf coordinates, the order is reversed: `I ≤ B` says that
the subgroup cut out by `I` contains the subgroup cut out by `B`, and `I = ⊥` says that it is the
whole group.

## Main declarations

* `TauCeti.HopfIdeal.finite_coinvariants_iff_exists_le_isBorelOverAlgClosed`: when the spectrum
  of the invariants represents `G/N`, the invariants are finite-dimensional exactly when `N`
  contains a Borel subgroup.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isNormal`: a normal closed subgroup of a
  connected group that contains a Borel subgroup is the whole group.
* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive`: a linearly
  reductive closed subgroup of a connected group that contains a Borel subgroup is the whole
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
/-- Let `N` be a closed subgroup of a reduced connected affine group `G` of finite type over an
algebraically closed field, such that the spectrum of the algebra of right `N`-invariant functions
represents `G/N`. If `N` contains a Borel subgroup of `G`, then every such function is constant. -/
theorem IsBorelOverAlgClosed.coinvariants_eq_bot_of_le [ConnectedSpace (PrimeSpectrum G)]
    [IsIso (I.fppfHomogeneousQuotientToCoinvariantsPoints (H := G.obj))] {B : HopfIdeal k G}
    (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) : I.coinvariants = ⊥ := by
  have : IsAlgClosed k := ((isBorelOverAlgClosed_iff k G B).mp hB).1
  have : Module.Finite k I.coinvariants :=
    finite_coinvariants_iff_exists_le_isBorelOverAlgClosed.mpr ⟨B, hB, hIB⟩
  -- The coordinate algebra of a reduced connected affine group of finite type over `k` is a domain.
  have : IsDomain G :=
    _root_.CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace k G.obj
  -- The invariant functions form a finite-dimensional domain over the algebraically closed field
  -- `k`, so they are constant.
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (⟨x, hx⟩ : I.coinvariants)
  exact Algebra.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

omit [IsAlgClosed k] in
/-- **A normal closed subgroup of a connected group that contains a Borel subgroup is the whole
group.** Let `G` be a reduced connected affine group of finite type over an algebraically closed
field, and let `I` cut out a normal closed subgroup `N` that contains the Borel subgroup cut out by
`B`. Then `I = ⊥`, that is `N = G`. The subgroup `N` need not be reduced.

Connectedness is needed: the trivial subgroup of a nontrivial finite constant group is normal and is
a Borel subgroup. -/
theorem IsBorelOverAlgClosed.eq_bot_of_le_of_isNormal [ConnectedSpace (PrimeSpectrum G)]
    {B : HopfIdeal k G} (hB : IsBorelOverAlgClosed k G B) (hIB : I ≤ B) (hI : I.IsNormal) :
    I = ⊥ := by
  have : IsIso (I.fppfHomogeneousQuotientToCoinvariantsPoints (H := G.obj)) :=
    IsNormal.isIso_fppfHomogeneousQuotientToCoinvariantsPoints (H := G.obj) hI
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing k G
  exact hI.eq_bot_of_coinvariants_eq_bot (IsNoetherian.noetherian _)
    (hB.coinvariants_eq_bot_of_le hIB)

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
  have := I.isIso_fppfHomogeneousQuotientToCoinvariantsPoints_of_isLinearlyReductive hlr
  exact eq_bot_of_coinvariants_eq_bot_of_isLinearlyReductive hlr (hB.coinvariants_eq_bot_of_le hIB)

end TauCeti.HopfIdeal
