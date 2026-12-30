/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# Connectedness of parabolic subgroups

Let `G` be a reductive group over a field of characteristic zero. This file proves that the
parabolic subgroups of `G` are geometrically connected.

Let the field be algebraically closed and let `P` be a parabolic subgroup containing the Borel
subgroup `B`. As `B` is connected, it is contained in the identity component `P°`, which is normal
in `P`. So `g⁻¹ B g ⊆ P°` for `g ∈ P(k)`, and `g ∈ P°(k)` because Borel subgroups are
self-normalizing. This argument applies to every group with a self-normalizing Borel subgroup.

The restriction to reductive groups in characteristic zero comes from the theorem used here that
Borel subgroups are self-normalizing
(`TauCeti.reductiveCommHopfAlgProperty.mem_quotientPointsSubgroup_of_conjugate_eq_self`).

## Main declarations

* `TauCeti.HopfIdeal.IsBorelOverAlgClosed.geometricallyConnected_of_isParabolicOverAlgClosed`:
  parabolic subgroups are connected if some Borel subgroup is self-normalizing.
* `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.geometricallyConnected` and
  `TauCeti.HopfIdeal.IsParabolic.geometricallyConnected`: parabolic subgroups of reductive groups in
  characteristic zero are connected.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.16.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.49.
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {B P : HopfIdeal k G}

/-- **Parabolic subgroups are connected** if some Borel subgroup `B` is its own normalizer on
rational points. The field is algebraically closed of any characteristic, and the group need not be
reductive. -/
theorem IsBorelOverAlgClosed.geometricallyConnected_of_isParabolicOverAlgClosed
    (hB : IsBorelOverAlgClosed k G B)
    (hN : ∀ g : WithConv (G →ₐ[k] k), B.conjugate g = B →
      g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of k k))
    (hP : IsParabolicOverAlgClosed k G P) :
    geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P).obj := by
  have := hP.isAlgClosed
  have := hP.isReduced
  obtain ⟨C, hC, hPC⟩ := hP.exists_le_isBorelOverAlgClosed
  have hC' : P.identityComponent ≤ C := identityComponent_le_of_le hPC
    ((isBorelOverAlgClosed_iff _ _ _).mp hC).2.prop.geometricallyConnected
  suffices h : P.identityComponent = P by
    rw [← h]
    exact P.geometricallyConnected_identityComponent
  refine le_antisymm (le_of_quotientPointsSubgroup_le (K := k) fun g hg ↦ ?_) P.le_identityComponent
  refine hC.mem_quotientPointsSubgroup_of_conjugate_le
    (fun _ ↦ hB.mem_quotientPointsSubgroup_of_conjugate_eq_self hN hC) hC' ?_
  rwa [← identityComponent_conjugate, conjugate_eq_self_of_mem_quotientPointsSubgroup _ hg]

variable [CharZero k]

/-- **Parabolic subgroups are connected**, for a reductive group over an algebraically closed field
of characteristic zero. -/
theorem IsParabolicOverAlgClosed.geometricallyConnected (hP : IsParabolicOverAlgClosed k G P)
    (hG : reductiveCommHopfAlgProperty k G) :
    geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P).obj := by
  obtain ⟨_, hB, _⟩ := hP.exists_le_isBorelOverAlgClosed
  exact hB.geometricallyConnected_of_isParabolicOverAlgClosed
    (fun _ ↦ hG.mem_quotientPointsSubgroup_of_conjugate_eq_self hB) hP

/-- **Parabolic subgroups are geometrically connected**, for a reductive group over a field of
characteristic zero. -/
theorem IsParabolic.geometricallyConnected (hP : IsParabolic k G.obj P)
    (hG : reductiveCommHopfAlgProperty k G) :
    geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P).obj := by
  have : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  exact .of_baseChange k (AlgebraicClosure k) _ <|
    (geometricallyConnectedCommHopfAlgProperty _).prop_of_iso
      (CommHopfAlgCat.quotientBaseChangeIso (K := AlgebraicClosure k) P)
      (((isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj P).mp
        hP).geometricallyConnected hG.baseChange)

end TauCeti.HopfIdeal
