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
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.BaseChange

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

* `TauCeti.HopfIdeal.IsParabolic.le_unipotentRadical_of_le`: `R_u(Q) ⊆ P`.
* `TauCeti.HopfIdeal.IsParabolic.unipotentRadical_le_unipotentRadical`: `R_u(Q) ⊆ R_u(P)`.
* `TauCeti.HopfIdeal.IsParabolic.unipotentRadicalPoints_le_unipotentRadicalPoints`: the same for
  the groups of rational points.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.1 and §14.18.
-/

public section

open CategoryTheory

namespace TauCeti.HopfIdeal

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k} {I J : HopfIdeal k G}

/-- If `P ⊆ Q` are closed subgroups and `P` is parabolic, then `P` contains the unipotent radical
of `Q`. Here `I` cuts out `P` and `J` cuts out `Q`. -/
theorem IsParabolic.le_unipotentRadical_of_le (hI : IsParabolic k G.obj I) (hJI : J ≤ I) :
    I ≤ J.unipotentRadical := by
  let K := AlgebraicClosure k
  let Q := FiniteTypeCommHopfAlgCat.quotient G J
  let f : G ⟶ Q := FiniteTypeCommHopfAlgCat.mkQuotient G J
  let F := FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) f
  have hF : Function.Surjective (FiniteTypeCommHopfAlgCat.toBialgHom F) :=
    CommHopfAlgCat.baseChangeMap_surjective f.hom (CommHopfAlgCat.mkQuotient_surjective _ _)
  obtain ⟨B, hB, hIB⟩ := hI.exists_le_isBorelOverAlgClosed
  -- The Borel subgroup `B` of `G` over `K` lies in `P`, hence in `Q`, where it is again Borel.
  have hker : kerOfSurjective (FiniteTypeCommHopfAlgCat.toBialgHom F) hF ≤ B := fun x hx ↦
    hIB (CommHopfAlgCat.baseChangeHopfIdeal_mono hJI
      ((CommHopfAlgCat.mem_baseChangeHopfIdeal_iff J x).mpr ((mem_kerOfSurjective _ _).mp hx)))
  have hBQ : IsBorelOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K) Q)
      (B.map (FiniteTypeCommHopfAlgCat.toBialgHom F)) := by
    refine .of_comapOfSurjective F hF ?_
    rwa [comapOfSurjective_map, sup_eq_left.mpr hker]
  -- So `B` contains the unipotent radical of `Q` over `K`, and `P ⊇ R_u(Q)` descends to `k`.
  have hle : I.map f.hom.hom ≤ FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q := by
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_le_iff_of_faithfullyFlat (K := K),
      CommHopfAlgCat.baseChangeHopfIdeal_map]
    exact (map_mono _ hIB).trans (hBQ.le_unipotentRadicalDefiningIdeal.trans
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_baseChange_le Q))
  rw [unipotentRadical_def]
  exact (map_le_iff_le_comapOfSurjective (CommHopfAlgCat.mkQuotient_surjective _ _)).mp hle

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
