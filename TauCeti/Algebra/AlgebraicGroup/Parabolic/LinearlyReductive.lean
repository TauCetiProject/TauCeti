/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Coinvariants

/-!
# Linearly reductive subgroups containing a Borel subgroup

Let `G` be a reduced connected affine group of finite type over an algebraically closed field `k`
and let `N` be a closed subgroup, cut out by the Hopf ideal `I`. If `N` contains a Borel subgroup of
`G`, then the functions on `G` invariant under `N` are the constants
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.coinvariants_eq_bot_of_le`). A linearly reductive
subgroup with only constant invariant functions is the whole group. Hence a linearly reductive
closed subgroup of a connected group that contains a Borel subgroup is the whole group
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_bot_of_le_of_isLinearlyReductive`). This applies to
a Borel subgroup that is a torus, tori being linearly reductive.

As everywhere for closed subgroups in Hopf coordinates, the order is reversed: `I ≤ B` says that
the subgroup cut out by `I` contains the subgroup cut out by `B`, and `I = ⊥` says that it is the
whole group.

## Main declarations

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
