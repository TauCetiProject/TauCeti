/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# Parabolic subgroups are connected

Let `G` be a smooth connected affine group over a field of any characteristic. This file proves that
every parabolic subgroup `P` of `G` is geometrically connected.

Over an algebraically closed field, the identity component `P°` contains a Borel subgroup `B` of
`G`, since `B` is connected. A rational point `p` of `P` normalizes `P°`, and a closed subgroup
containing a Borel subgroup is its own normalizer on rational points
(`TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_self_iff_of_le_of_smooth_of_connectedSpace`),
so `p` lies in `P°`. As `P` is reduced, `P = P°`. Over an arbitrary field the statement descends
from an algebraic closure.

Connectedness is part of the hypotheses of the structure theory of `P`: over a perfect field a
smooth connected group modulo its unipotent radical is reductive.

## Main declarations

* `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.geometricallyConnected`: a parabolic subgroup over an
  algebraically closed field is connected.
* `TauCeti.HopfIdeal.IsParabolic.geometricallyConnected`: a parabolic subgroup over any field is
  geometrically connected.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.16.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §23.1.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.49.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k]

/-- **Parabolic subgroups are connected**, over an algebraically closed field. Here `P` is a
parabolic subgroup of a smooth connected affine group; the group need not be reductive. -/
theorem IsParabolicOverAlgClosed.geometricallyConnected {G : FiniteTypeCommHopfAlgCat.{u, u} k}
    [Algebra.Smooth k G] [ConnectedSpace (PrimeSpectrum G)] {P : HopfIdeal k G}
    (hP : IsParabolicOverAlgClosed k G P) :
    geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj P) := by
  have := hP.isAlgClosed
  have : IsReduced (G ⧸ P.toIdeal) := hP.isReduced
  obtain ⟨B, hB, hPB⟩ := hP.exists_le_isBorelOverAlgClosed
  have hB₀ : P.identityComponent ≤ B := identityComponent_le_of_le hPB
    ((isBorelOverAlgClosed_iff ..).mp hB).2.prop.geometricallyConnected
  -- A rational point of `P` normalizes `P°`, so it lies in `P°`.
  have hP₀ : P.identityComponent ≤ P := by
    refine le_of_quotientPointsSubgroup_le (K := k) fun p hp ↦ ?_
    refine (hB.conjugate_eq_self_iff_of_le_of_smooth_of_connectedSpace hB₀ p).mp ?_
    rw [← identityComponent_conjugate, conjugate_eq_self_of_mem_quotientPointsSubgroup P hp]
  have h := P.geometricallyConnected_identityComponent
  rwa [le_antisymm hP₀ P.le_identityComponent] at h

/-- **Parabolic subgroups are geometrically connected**, over any field. Here `P` is a parabolic
subgroup of a smooth geometrically connected affine group; the group need not be reductive. -/
theorem IsParabolic.geometricallyConnected {H : _root_.CommHopfAlgCat.{u} k} [Algebra.Smooth k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) {P : HopfIdeal k H}
    (hP : IsParabolic k H P) :
    geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H P) := by
  let K := AlgebraicClosure k
  let G : FiniteTypeCommHopfAlgCat.{u, u} K := FiniteTypeCommHopfAlgCat.baseChange (K := K)
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  have : Algebra.Smooth K G := Algebra.Smooth.baseChange k H K
  have : ConnectedSpace (PrimeSpectrum G) := hH.connectedSpace_algebraicClosureBaseChange
  have h := ((isParabolic_iff_isParabolicOverAlgClosed_baseChange k H P).mp
    hP).geometricallyConnected (G := G)
  exact .of_baseChange k K _ ((geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
    (CommHopfAlgCat.quotientBaseChangeIso (K := K) P) h)

end TauCeti.HopfIdeal
