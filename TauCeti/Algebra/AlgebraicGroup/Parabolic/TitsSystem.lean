/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Type
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# Types of parabolic subgroup schemes from a Tits system on rational points

Let `G` be an affine group of finite type over an algebraically closed field `k`, with coordinate
Hopf algebra `H`, and let `B` be a closed subgroup of `G`. Suppose that the group `G(k)` of
rational points carries a Tits system whose distinguished subgroup is `B(k)`. For a connected
reductive group and a Borel subgroup `B`, the Bruhat decomposition provides one; for a Chevalley
group and its standard Borel subgroup it is `TauCeti.DynkinType.ChevalleyDatum.pointsTitsSystem`.

The rational points `Q(k)` of a closed subgroup `Q` containing `B` form a subgroup of `G(k)`
containing `B(k)`, so they are the standard parabolic `P_J(k) = B(k) W_J B(k)` of exactly one set
`J` of simple reflections: the type `TauCeti.TitsSystem.parabolicType` of `Q(k)`. A reduced closed
subgroup is determined by its rational points, so for reduced closed subgroups containing `B` the
type detects inclusion and equality. This gives an order embedding of the reduced closed subgroups
containing `B`, ordered by inclusion, into the subsets of the simple reflections. In characteristic
zero, where Cartier's theorem makes every closed subgroup reduced, it is defined on all closed
subgroups containing `B`. This file does not show that every subset `J` occurs, which needs the
points `P_J(k)` of each standard parabolic to be the points of a closed subgroup.

If `B` is moreover a Borel subgroup, every parabolic subgroup `P` of `G` has a conjugate containing
`B`, so `P(k)` contains a conjugate of `B(k)`. The type is invariant under conjugation, and two
parabolic subgroups have the same type exactly when they are conjugate by a rational point. So
parabolic subgroups are classified up to conjugacy by an injective map to the subsets of the simple
reflections.

Hopf ideals reverse inclusion: `Q ≤ B` says that the subgroup cut out by `Q` contains the one cut
out by `B`.

## Main declarations

In the `TauCeti.TitsSystem` namespace:

* `parabolicType_quotientPointsSubgroup_subset_iff`: for reduced closed subgroups containing `B`,
  types are ordered as the subgroups are.
* `parabolicType_quotientPointsSubgroup_inj`: such subgroups with the same type are equal.
* `parabolicTypeOrderEmbedding` and `parabolicTypeOrderEmbeddingOfCharZero`: the type as an order
  embedding of the reduced closed subgroups containing `B`, and in characteristic zero of all
  closed subgroups containing `B`, into the subsets of the simple reflections.
* `parabolicType_quotientPointsSubgroup_conjugate`: the type is invariant under conjugation.
* `parabolicType_quotientPointsSubgroup_eq_iff_exists_conjugate_eq`: two parabolic subgroups have
  the same type exactly when they are conjugate.
* `parabolicType_quotientPointsSubgroup_eq_iff`: a parabolic subgroup has type `J` exactly when a
  conjugate of it has the points `P_J(k)`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §29.3 and §30.1.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 21.91.
-/

public section

open scoped Pointwise

namespace TauCeti.TitsSystem

universe u v

variable {k : Type u} [Field k]

section Containing

variable {H : FiniteTypeCommHopfAlgCat.{u, v} k}
variable (T : TitsSystem (WithConv (H →ₐ[k] k))) {B P Q : HopfIdeal k H}

/-- The type of the rational points of a closed subgroup is invariant under conjugation by
rational points. -/
theorem parabolicType_quotientPointsSubgroup_conjugate (P : HopfIdeal k H)
    (g : WithConv (H →ₐ[k] k)) :
    T.parabolicType
        (CommHopfAlgCat.quotientPointsSubgroup H.obj (P.conjugate g) (CommAlgCat.of k k)) =
      T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k)) := by
  rw [CommHopfAlgCat.quotientPointsSubgroup_conjugate_eq_conj_smul, parabolicType_conj_smul]

section SubgroupB

variable {T}
variable (hT : T.subgroupB =
  CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
include hT

/-- The rational points of a closed subgroup containing `B` contain the distinguished subgroup
`B(k)` of the Tits system. -/
theorem subgroupB_le_quotientPointsSubgroup (hPB : P ≤ B) :
    T.subgroupB ≤ CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) :=
  hT ▸ CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj hPB _

variable [IsAlgClosed k]

/-- **Types order the reduced closed subgroups containing `B`.** For closed subgroups `P` and `Q`
containing `B`, with `P` reduced, the type of `P(k)` is contained in that of `Q(k)` exactly when
`P` is contained in `Q`. In Hopf ideal order the inclusion is `Q ≤ P`. -/
theorem parabolicType_quotientPointsSubgroup_subset_iff
    [IsReduced (CommHopfAlgCat.quotient H.obj P)] (hPB : P ≤ B) (hQB : Q ≤ B) :
    T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k)) ⊆
        T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)) ↔
      Q ≤ P := by
  rw [T.parabolicType_subset_parabolicType_iff (subgroupB_le_quotientPointsSubgroup hT hPB)
    (subgroupB_le_quotientPointsSubgroup hT hQB)]
  -- A reduced closed subgroup is determined by its rational points.
  exact ⟨HopfIdeal.le_of_quotientPointsSubgroup_le (K := k),
    fun h ↦ CommHopfAlgCat.quotientPointsSubgroup_le_of_le H.obj h _⟩

/-- **Reduced closed subgroups containing `B` are determined by their type.** -/
theorem parabolicType_quotientPointsSubgroup_inj [IsReduced (CommHopfAlgCat.quotient H.obj P)]
    [IsReduced (CommHopfAlgCat.quotient H.obj Q)] (hPB : P ≤ B) (hQB : Q ≤ B) :
    T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k)) =
        T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)) ↔
      P = Q := by
  rw [Set.Subset.antisymm_iff, parabolicType_quotientPointsSubgroup_subset_iff hT hPB hQB,
    parabolicType_quotientPointsSubgroup_subset_iff hT hQB hPB, le_antisymm_iff, and_comm]

variable (T) in
/-- **The type classifies the reduced closed subgroups containing `B`.** Sending a reduced closed
subgroup `P` containing `B` to the type of `P(k)` is an order embedding into the subsets of the
simple reflections, for inclusion of subgroups, which is the order dual of the order on Hopf
ideals. -/
noncomputable def parabolicTypeOrderEmbedding :
    {P : HopfIdeal k H // P ≤ B ∧ IsReduced (CommHopfAlgCat.quotient H.obj P)}ᵒᵈ ↪o
      Set T.simple :=
  OrderEmbedding.ofMapLEIff
    (fun P ↦ T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj
      (OrderDual.ofDual P).val (CommAlgCat.of k k)))
    fun P Q ↦ by
      have := (OrderDual.ofDual P).property.2
      exact parabolicType_quotientPointsSubgroup_subset_iff hT (OrderDual.ofDual P).property.1
        (OrderDual.ofDual Q).property.1

/-- The order embedding sends a reduced closed subgroup `P ⊇ B` to the type of `P(k)`. -/
@[simp]
theorem parabolicTypeOrderEmbedding_apply
    (P : {P : HopfIdeal k H // P ≤ B ∧ IsReduced (CommHopfAlgCat.quotient H.obj P)}ᵒᵈ) :
    parabolicTypeOrderEmbedding T hT P =
      T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj (OrderDual.ofDual P).val
        (CommAlgCat.of k k)) :=
  (rfl)

variable (T) in
/-- **In characteristic zero the type classifies all closed subgroups containing `B`.** By
Cartier's theorem every closed subgroup is smooth, hence reduced, so sending a closed subgroup `P`
containing `B` to the type of `P(k)` is an order embedding into the subsets of the simple
reflections. -/
noncomputable def parabolicTypeOrderEmbeddingOfCharZero [CharZero k] :
    {P : HopfIdeal k H // P ≤ B}ᵒᵈ ↪o Set T.simple :=
  OrderEmbedding.ofMapLEIff
    (fun P ↦ T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj
      (OrderDual.ofDual P).val (CommAlgCat.of k k)))
    fun P Q ↦ by
      have : IsReduced (CommHopfAlgCat.quotient H.obj (OrderDual.ofDual P).val) :=
        isReduced_of_smoothCommHopfAlgProperty (smoothCommHopfAlgProperty_of_charZero k _)
      exact parabolicType_quotientPointsSubgroup_subset_iff hT (OrderDual.ofDual P).property
        (OrderDual.ofDual Q).property

/-- The order embedding sends a closed subgroup `P` containing `B` to the type of `P(k)`. -/
@[simp]
theorem parabolicTypeOrderEmbeddingOfCharZero_apply [CharZero k]
    (P : {P : HopfIdeal k H // P ≤ B}ᵒᵈ) :
    parabolicTypeOrderEmbeddingOfCharZero T hT P =
      T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj (OrderDual.ofDual P).val
        (CommAlgCat.of k k)) :=
  (rfl)

end SubgroupB

end Containing

section Borel

-- Borel conjugacy is stated for coordinate algebras in the universe of the base field.
variable {H : FiniteTypeCommHopfAlgCat.{u, u} k} {T : TitsSystem (WithConv (H →ₐ[k] k))}
  {B P Q : HopfIdeal k H}
variable (hT : T.subgroupB =
    CommHopfAlgCat.quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
  (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
include hT hB

/-- The rational points of a parabolic subgroup contain a conjugate of `B(k)`. -/
theorem exists_subgroupB_le_conj_smul_quotientPointsSubgroup
    (hP : HopfIdeal.IsParabolicOverAlgClosed k H P) :
    ∃ g : WithConv (H →ₐ[k] k), T.subgroupB ≤
      MulAut.conj g • CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k) := by
  obtain ⟨g, hg⟩ := hP.exists_conjugate_le hB
  exact ⟨g, CommHopfAlgCat.quotientPointsSubgroup_conjugate_eq_conj_smul P g ▸
    subgroupB_le_quotientPointsSubgroup hT hg⟩

/-- **Parabolic subgroups are classified up to conjugacy by their type.** Two parabolic subgroups
`P` and `Q` have the same type exactly when `g P g⁻¹ = Q` for a rational point `g`. -/
theorem parabolicType_quotientPointsSubgroup_eq_iff_exists_conjugate_eq
    (hP : HopfIdeal.IsParabolicOverAlgClosed k H P)
    (hQ : HopfIdeal.IsParabolicOverAlgClosed k H Q) :
    T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k)) =
        T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)) ↔
      ∃ g : WithConv (H →ₐ[k] k), P.conjugate g = Q := by
  have := hP.isAlgClosed
  rw [T.parabolicType_eq_parabolicType_iff
    (exists_subgroupB_le_conj_smul_quotientPointsSubgroup hT hB hP)
    (exists_subgroupB_le_conj_smul_quotientPointsSubgroup hT hB hQ)]
  refine exists_congr fun g ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- Both subgroups are smooth, hence reduced, so their rational points determine them.
    have := (hP.conjugate g).isReduced
    have := hQ.isReduced
    exact HopfIdeal.eq_of_quotientPointsSubgroup_eq (K := k)
      ((CommHopfAlgCat.quotientPointsSubgroup_conjugate_eq_conj_smul P g).trans h)
  · rw [← h, CommHopfAlgCat.quotientPointsSubgroup_conjugate_eq_conj_smul]

/-- A parabolic subgroup `P` has type `J` exactly when the rational points of some conjugate
`g P g⁻¹` are the standard parabolic `P_J(k)` of the Tits system. -/
theorem parabolicType_quotientPointsSubgroup_eq_iff
    (hP : HopfIdeal.IsParabolicOverAlgClosed k H P) (J : Set T.simple) :
    T.parabolicType (CommHopfAlgCat.quotientPointsSubgroup H.obj P (CommAlgCat.of k k)) = J ↔
      ∃ g : WithConv (H →ₐ[k] k),
        CommHopfAlgCat.quotientPointsSubgroup H.obj (P.conjugate g) (CommAlgCat.of k k) =
          T.standardParabolic J := by
  simp only [CommHopfAlgCat.quotientPointsSubgroup_conjugate_eq_conj_smul]
  exact T.parabolicType_eq_iff_exists_conj_smul_eq
    (exists_subgroupB_le_conj_smul_quotientPointsSubgroup hT hB hP) J

end Borel

end TauCeti.TitsSystem
