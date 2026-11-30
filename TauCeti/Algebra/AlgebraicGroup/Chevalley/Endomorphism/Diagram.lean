/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.Standard
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.GraphAutomorphism

/-!
# Graph automorphisms as based endomorphisms

Every pinned graph automorphism `TauCeti.DynkinType.chevalleyGraphAut` of the simply
connected Chevalley datum `TauCeti.DynkinType.scChevalleyDatum` is a based endomorphism
(`TauCeti.DynkinType.isBased_chevalleyGraphAut`).

## Main results

* `TauCeti.DynkinType.isBased_chevalleyGraphAut`: every pinned graph automorphism of
  `scChevalleyDatum` is a based endomorphism over every commutative ring.
* `TauCeti.DynkinType.isStandard_chevalleyGraphAut`: every pinned graph automorphism of
  `scChevalleyDatum` is a standard endomorphism over every commutative ring.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 10.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  §§1.15–1.17.
-/

public section

namespace TauCeti.DynkinType

open Multiplicative

universe v

private theorem map_range_rootSubgroupPoints_chevalleyGraphAut {t : DynkinType} (ht : t.Valid)
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A]
    (α : Fin t.numRoots) :
    ((t.scChevalleyDatum ht).rootSubgroupPoints α A).range.map
        (t.chevalleyGraphAut ht hσ A).toMonoidHom =
      ((t.scChevalleyDatum ht).rootSubgroupPoints (t.diagramRootPerm ht hσ α) A).range :=
  (t.scChevalleyDatum ht).map_range_rootSubgroupPoints_of_comp_eq
    (f := AddMonoidHom.mulLeft
      ((Int.castRingHom A) (t.chevalleyDiagramSign ht hσ α)))
    (Units.map (Int.castRingHom A).toMonoidHom
      (t.chevalleyDiagramSign ht hσ α)).mulLeft_bijective.surjective
    fun u => by simp

/-- Every pinned graph automorphism of `scChevalleyDatum` is a based endomorphism over every
commutative ring. -/
theorem isBased_chevalleyGraphAut {t : DynkinType} (ht : t.Valid)
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A] :
    (t.scChevalleyDatum ht).IsBased (t.chevalleyGraphAut ht hσ A).toMonoidHom := by
  have hinj : Function.Injective ⇑(t.diagramAut ht hσ)⁻¹.toHom.weightMap := by
    intro x y hxy
    funext i
    have h := congrFun hxy (σ.symm i)
    simpa [diagramAut_inv_weightMap] using h
  refine ((t.scChevalleyDatum ht).isBased_def _).mpr
    ⟨((t.scChevalleyDatum ht).isStandard_def _).mpr
      ⟨⟨(t.diagramAut ht hσ)⁻¹.toHom.weightMap, hinj,
          t.isCharacterMap_chevalleyGraphAut ht hσ A⟩, fun α =>
        ⟨t.diagramRootPerm ht hσ α,
          map_range_rootSubgroupPoints_chevalleyGraphAut ht hσ A α⟩⟩,
      fun α hα => ⟨t.diagramRootPerm ht hσ α,
        by simpa only [mem_posRoots, isPos_diagramRootPerm_iff] using hα,
        map_range_rootSubgroupPoints_chevalleyGraphAut ht hσ A α⟩⟩

/-- Every pinned graph automorphism of `scChevalleyDatum` is a standard endomorphism over every
commutative ring. -/
theorem isStandard_chevalleyGraphAut {t : DynkinType} (ht : t.Valid)
    {σ : Equiv.Perm (Fin t.rank)} (hσ : σ ∈ t.diagramSymmetry) (A : Type v) [CommRing A] :
    (t.scChevalleyDatum ht).IsStandard (t.chevalleyGraphAut ht hσ A).toMonoidHom :=
  (t.isBased_chevalleyGraphAut ht hσ A).isStandard

section Field

variable {t : DynkinType} (ht : t.Valid) {σ : Equiv.Perm (Fin t.rank)}
  (hσ : σ ∈ t.diagramSymmetry) (K : Type v) [Field K] [Infinite K]

/-- Over an infinite field, the character map of `chevalleyGraphAut` is the inverse diagram
automorphism's weight map. -/
@[simp] theorem characterMap_chevalleyGraphAut :
    (t.isStandard_chevalleyGraphAut ht hσ K).characterMap =
      (t.diagramAut ht hσ)⁻¹.toHom.weightMap :=
  (t.isStandard_chevalleyGraphAut ht hσ K).characterMap_eq_of_isCharacterMap
    (t.isCharacterMap_chevalleyGraphAut ht hσ K)

/-- Over an infinite field, the root permutation of `chevalleyGraphAut` is
`t.diagramRootPerm ht hσ`. -/
@[simp] theorem rootPerm_chevalleyGraphAut :
    (t.isStandard_chevalleyGraphAut ht hσ K).rootPerm = t.diagramRootPerm ht hσ :=
  Equiv.ext fun α => (t.isStandard_chevalleyGraphAut ht hσ K).rootPerm_eq_of_map_range
    (map_range_rootSubgroupPoints_chevalleyGraphAut ht hσ K α)

/-- Over an infinite field with divisible units, the scaling unit of `chevalleyGraphAut` on
the `α`-root subgroup is the diagram sign `t.chevalleyDiagramSign ht hσ α`. -/
@[simp] theorem rootUnit_chevalleyGraphAut [RootableBy Kˣ ℕ] (α : Fin t.numRoots) :
    (t.isStandard_chevalleyGraphAut ht hσ K).rootUnit α =
      Units.map (Int.castRingHom K).toMonoidHom (t.chevalleyDiagramSign ht hσ α) :=
  ((t.isStandard_chevalleyGraphAut ht hσ K).eq_of_map_rootSubgroupPoints
    (β := t.diagramRootPerm ht hσ α)
    (c := Units.map (Int.castRingHom K).toMonoidHom (t.chevalleyDiagramSign ht hσ α))
    (g := RingHom.id K) fun u => by simp).2.1.symm

/-- Over an infinite field with divisible units, the field endomorphism of `chevalleyGraphAut` is
`RingHom.id K`. -/
@[simp] theorem fieldEnd_chevalleyGraphAut [RootableBy Kˣ ℕ] (α : Fin t.numRoots) :
    (t.isStandard_chevalleyGraphAut ht hσ K).fieldEnd α = RingHom.id K :=
  ((t.isStandard_chevalleyGraphAut ht hσ K).eq_of_map_rootSubgroupPoints
    (β := t.diagramRootPerm ht hσ α)
    (c := Units.map (Int.castRingHom K).toMonoidHom (t.chevalleyDiagramSign ht hσ α))
    (g := RingHom.id K) fun u => by simp).2.2.symm

end Field

end TauCeti.DynkinType
