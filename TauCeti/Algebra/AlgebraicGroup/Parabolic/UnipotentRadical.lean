/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Unipotent radicals of nested parabolic subgroups

Let `G` be an affine group of finite type over a field `k`, let `P ⊆ Q` be closed subgroups of `G`,
and let `P` be parabolic. Then `R_u(Q) ⊆ R_u(P)`: the larger subgroup has the smaller unipotent
radical. Indeed, over an algebraic closure `P` contains a Borel subgroup `B` of `G`, which is also a
Borel subgroup of `Q`, so `B` contains the unipotent radical of `Q`. Hence `R_u(Q) ⊆ P`, and
`R_u(Q)`, being a smooth connected unipotent normal subgroup of `Q`, is one of `P`.

Closed subgroups are cut out by Hopf ideals, and the order is reversed: `J ≤ I` says that the
subgroup cut out by `I` is contained in the one cut out by `J`.

## Main results

* `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.le_unipotentRadical_of_le` and
  `TauCeti.HopfIdeal.IsParabolic.le_unipotentRadical_of_le`: `R_u(Q) ⊆ P`.
* `TauCeti.HopfIdeal.IsParabolic.unipotentRadical_le_unipotentRadical`: `R_u(Q) ⊆ R_u(P)`.
* `TauCeti.HopfIdeal.IsParabolic.unipotentRadicalPoints_le_unipotentRadicalPoints`: the same for
  the groups of rational points.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§11.1–11.2, 11.21 and 14.18.
* J. S. Milne, *Algebraic Groups* (2017), §17.c.
-/

public section

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {I J : HopfIdeal k G}

/-- Over an algebraically closed field, if `P ⊆ Q` are closed subgroups and `P` is parabolic, then
`P` contains the unipotent radical of `Q`. Here `I` cuts out `P` and `J` cuts out `Q`. -/
theorem IsParabolicOverAlgClosed.le_unipotentRadical_of_le (hI : IsParabolicOverAlgClosed k G I)
    (hJI : J ≤ I) : I ≤ J.unipotentRadical := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_le_isBorelOverAlgClosed
  refine hIB.trans ?_
  -- `B` is a Borel subgroup of `Q`, so it contains the unipotent radical of `Q`
  rw [unipotentRadical_def, ← comapOfSurjective_map_mkBialgHom (hJI.trans hIB)]
  exact comapOfSurjective_mono _ _
    (hB.map_of_le (hJI.trans hIB)).le_unipotentRadicalDefiningIdeal

/-- If `P ⊆ Q` are closed subgroups and `P` is parabolic, then `P` contains the unipotent radical
of `Q`. Here `I` cuts out `P` and `J` cuts out `Q`. -/
theorem IsParabolic.le_unipotentRadical_of_le (hI : IsParabolic k G.obj I) (hJI : J ≤ I) :
    I ≤ J.unipotentRadical := by
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := AlgebraicClosure k)]
  exact (((isParabolic_iff_isParabolicOverAlgClosed_baseChange k G.obj I).mp
    hI).le_unipotentRadical_of_le (CommHopfAlgCat.baseChangeHopfIdeal_mono hJI)).trans
      J.unipotentRadical_baseChangeHopfIdeal_le

/-- **The unipotent radical reverses inclusions of parabolic subgroups.** If `P ⊆ Q` are closed
subgroups and `P` is parabolic, then `R_u(Q) ⊆ R_u(P)`. Here `I` cuts out `P` and `J` cuts out
`Q`. -/
theorem IsParabolic.unipotentRadical_le_unipotentRadical (hI : IsParabolic k G.obj I)
    (hJI : J ≤ I) : I.unipotentRadical ≤ J.unipotentRadical :=
  (unipotentRadical_le_unipotentRadical_iff hJI).mpr (hI.le_unipotentRadical_of_le hJI)

/-- If `P ⊆ Q` are closed subgroups and `P` is parabolic, then `R_u(Q)(k) ⊆ R_u(P)(k)`. -/
theorem IsParabolic.unipotentRadicalPoints_le_unipotentRadicalPoints
    (hI : IsParabolic k G.obj I) (hJI : J ≤ I) :
    J.unipotentRadicalPoints ≤ I.unipotentRadicalPoints :=
  CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj
    (hI.unipotentRadical_le_unipotentRadical hJI) _

end TauCeti.HopfIdeal
