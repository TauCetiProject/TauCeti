/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
public import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Recovering reduced closed subgroups from geometric points

Let `H` be a commutative Hopf algebra over a field and fix an algebraically closed extension. A
Hopf ideal `I` cuts out the subgroup of extension-valued points of `H` that vanish on `I`. If the
quotient `H/I` is reduced and of finite type, its points separate functions, so this subgroup
determines `I`.

The order statement is contravariant: if every point cut out by `J` is also cut out by `I`, then
`I ≤ J`, provided `H/J` is reduced and of finite type. Applying it in both directions shows that
two reduced finite-type closed subgroups with the same points have the same defining Hopf ideal.

The same separation of functions shows that a morphism from a reduced affine group of finite type is
determined by its effect on these points.

## Main declarations

* `BialgHom.ext_of_forall_mapDomain_eq`: morphisms from a reduced finite-type affine group that
  agree on algebraically closed points are equal.
* `BialgHom.eq_unit_comp_counit_of_forall_mapDomain_eq_one`: such a morphism is trivial if it is
  trivial on algebraically closed points.
* `TauCeti.HopfIdeal.le_of_quotientPointsSubgroup_le`: recover an inclusion of Hopf ideals from
  the reverse inclusion of their algebraically closed point subgroups.
* `TauCeti.HopfIdeal.eq_bot_of_quotientPointsSubgroup_eq_top`: a closed subgroup containing
  all geometric points of a reduced finite-type affine group is the whole group.
* `TauCeti.HopfIdeal.eq_of_quotientPointsSubgroup_eq`: reduced finite-type closed subgroups are
  determined by their algebraically closed points.
* `TauCeti.HopfIdeal.eq_of_le_of_isCocomm_of_maximal_points`: a maximal commutative subgroup
  of geometric points rules out larger reduced commutative closed subgroups.

## References

* J. S. Milne, *Algebraic Groups* (2017), Sections 1.d and 2.a.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 3.2.

This is the point-separation input for maximal tori. It allows pointwise centralizer calculations to
determine reduced closed subgroup schemes.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u v w

section Hom

variable {k H Q : Type*} [Field k] [CommRing H] [Bialgebra k H] [Algebra.FiniteType k H]
  [IsReduced H] [Semiring Q] [Bialgebra k Q] (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K]

/-- **A morphism from a reduced affine group of finite type is determined by its effect on points**
over one algebraically closed extension of the ground field. -/
theorem _root_.BialgHom.ext_of_forall_mapDomain_eq {f g : Q →ₐc[k] H}
    (h : ∀ p : WithConv (H →ₐ[k] K), BialgHom.mapDomain f p = BialgHom.mapDomain g p) : f = g :=
  BialgHom.ext fun x ↦ eq_of_forall_algHom_apply_eq (k := k) (K := K) fun p ↦
    (BialgHom.mapDomain_apply_apply f (toConv p) x).symm.trans <|
      (DFunLike.congr_fun (congrArg ofConv (h (toConv p))) x).trans
        (BialgHom.mapDomain_apply_apply g (toConv p) x)

/-- A morphism from a reduced affine group of finite type is trivial if it is trivial on points over
one algebraically closed extension of the ground field. -/
theorem _root_.BialgHom.eq_unit_comp_counit_of_forall_mapDomain_eq_one {f : Q →ₐc[k] H}
    (h : ∀ p : WithConv (H →ₐ[k] K), BialgHom.mapDomain f p = 1) :
    f = (Bialgebra.unitBialgHom k H).comp (Bialgebra.counitBialgHom k Q) :=
  BialgHom.ext_of_forall_mapDomain_eq K fun p ↦
    (h p).trans (BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom p).symm

end Hom

namespace HopfIdeal

variable {k : Type u} [Field k]
variable {K : Type w} [Field K] [Algebra k K] [IsAlgClosed K]
variable {H : _root_.CommHopfAlgCat.{v} k} {I J : HopfIdeal k H}

/-- Recover an inclusion of Hopf ideals from the reverse inclusion of their point subgroups.

Only the quotient by the ideal on the right of the conclusion must be reduced and of finite
type. Those hypotheses make its `K`-valued points separate functions. -/
theorem le_of_quotientPointsSubgroup_le
    [Algebra.FiniteType k (CommHopfAlgCat.quotient H J)]
    [IsReduced (CommHopfAlgCat.quotient H J)]
    (hpoints : CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k K) ≤
      CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K)) :
    I ≤ J := by
  intro x hx
  apply HopfIdeal.mem_toIdeal.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply eq_of_forall_algHom_apply_eq (k := k) (K := K)
  intro f
  let g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k K) :=
    CommHopfAlgCat.quotientPointsHom H J (CommAlgCat.of k K) (toConv f)
  have hgJ : g ∈ CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k K) :=
    CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup H J
      (CommAlgCat.of k K) (toConv f)
  have hgI := hpoints hgJ
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hgI
  have hzero :
      ((CommHopfAlgCat.quotientPointsHom H J (CommAlgCat.of k K) (toConv f)).ofConv) x = 0 :=
    by simpa only [g] using hgI x hx
  rw [CommHopfAlgCat.quotientPointsHom_apply_apply] at hzero
  simpa only [WithConv.ofConv_toConv, map_zero, Ideal.Quotient.mkₐ_eq_mk] using hzero

/-- A closed subgroup containing all geometric points of a reduced affine group of finite
type is the whole group. Only the ambient coordinate algebra needs to be reduced. -/
theorem eq_bot_of_quotientPointsSubgroup_eq_top [Algebra.FiniteType k H] [IsReduced H]
    (hpoints : CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K) = ⊤) :
    I = ⊥ := by
  have : IsReduced (CommHopfAlgCat.quotient H (⊥ : HopfIdeal k H)) :=
    (CommHopfAlgCat.isReduced_quotient_bot_iff H).mpr inferInstance
  exact le_bot_iff.mp (le_of_quotientPointsSubgroup_le (K := K) (J := ⊥) (I := I)
    (le_top.trans hpoints.ge))

/-- Two reduced finite-type closed subgroups of an affine group have the same defining Hopf ideal
when they have the same points over an algebraically closed extension. -/
theorem eq_of_quotientPointsSubgroup_eq
    [Algebra.FiniteType k (CommHopfAlgCat.quotient H I)]
    [IsReduced (CommHopfAlgCat.quotient H I)]
    [Algebra.FiniteType k (CommHopfAlgCat.quotient H J)]
    [IsReduced (CommHopfAlgCat.quotient H J)]
    (hpoints : CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K) =
      CommHopfAlgCat.quotientPointsSubgroup H J (CommAlgCat.of k K)) :
    I = J := by
  apply le_antisymm
  · apply le_of_quotientPointsSubgroup_le (K := K)
    rw [hpoints]
  · apply le_of_quotientPointsSubgroup_le (K := K)
    rw [hpoints]

/-- A reduced commutative closed overgroup is determined by a maximal commutative subgroup
of geometric points, even when those points are embedded into another group. Only the competing
quotient needs to be reduced and of finite type. -/
theorem eq_of_le_of_isCocomm_of_maximal_points
    {G : Type*} [Group G] (T : HopfIdeal k H)
    (φ : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k K) →* G)
    (hφ : Function.Injective φ) {S : Subgroup G}
    (hT : (CommHopfAlgCat.quotientPointsSubgroup H T (CommAlgCat.of k K)).map φ = S)
    (hmax : ∀ (P : Subgroup G) [IsMulCommutative P], S ≤ P → P = S)
    (I : HopfIdeal k H)
    [Algebra.FiniteType k (CommHopfAlgCat.quotient H I)]
    [IsReduced (CommHopfAlgCat.quotient H I)]
    [Coalgebra.IsCocomm k (CommHopfAlgCat.quotient H I)]
    (hI : I ≤ T) : I = T := by
  let GI := CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k K)
  let _ : IsMulCommutative GI :=
    CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup H I (CommAlgCat.of k K)
  let _ : IsMulCommutative (GI.map φ) := Subgroup.map_isMulCommutative GI φ
  have hmap : GI.map φ =
      (CommHopfAlgCat.quotientPointsSubgroup H T (CommAlgCat.of k K)).map φ := by
    rw [hT]
    apply hmax
    rw [← hT]
    exact Subgroup.map_mono (CommHopfAlgCat.quotientPointsSubgroup_le_of_le H hI _)
  have hpoints := Subgroup.map_injective hφ hmap
  exact le_antisymm hI (le_of_quotientPointsSubgroup_le hpoints.le)

end HopfIdeal

end TauCeti
