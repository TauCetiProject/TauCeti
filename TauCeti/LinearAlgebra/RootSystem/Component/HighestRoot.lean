/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Base
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Dominance
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Positive
import TauCeti.LinearAlgebra.RootSystem.Component.BaseChange.Basic
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The highest root of an irreducible component

Let `b` be a base of a finite, reduced, crystallographic root pairing `P` over a field of
characteristic zero. Neither irreducibility nor that the roots span is assumed, so `P` can be the
root datum of a reductive group with its scalars extended. Each irreducible component `C` of `P`
(`RootPairing.Component`) has a **highest root** `θ_C`, the root of `C` lying above every root of
`C`, and a **highest short root** `θ_(s,C)`, the root of `C` whose coroot lies above every coroot
of `C`. This file defines both as indices of roots of `P`, so that no component pairing is needed
to state results about them, and proves the bounds they satisfy.

The definitions pick a root of `C` of maximal height and a root of `C` whose coroot has maximal
height, as `RootPairing.Base.highestRoot` does for the whole pairing. The main theorem follows from
the irreducible case applied to the component pairing of the root system on the spans of the roots
and of the coroots.

## Main definitions

* `RootPairing.Base.componentHighestRoot`: the highest root of an irreducible component.
* `RootPairing.Base.componentHighestShortRoot`: the highest short root of an irreducible component.

## Main results

* `RootPairing.Base.root_componentHighestRoot_sub_mem_posRootCone`: **every root of `C` lies below
  the highest root of `C`**, and `RootPairing.Base.eq_componentHighestRoot_iff`: it is the only root
  of `C` with this property.
* `RootPairing.Base.coroot_componentHighestShortRoot_sub_mem_posRootCone`: every coroot of `C` lies
  below the coroot of the highest short root of `C`.
* `RootPairing.Base.coroot'_le_coroot'_componentHighestShortRoot`: at a weight where the simple
  coroots are nonnegative, the coroot of `θ_(s,C)` takes the largest value of all coroots of `C`.
* `RootPairing.Base.mul_coroot'_le_mul_coroot'_componentHighestRoot`: for a symmetrizer `d`, at such
  a weight `y` the largest of the `d_β ⟨y, β^∨⟩` for `β` in `C` is the one at `θ_C`.
* `RootPairing.Base.coe_highestRoot_componentBase`,
  `RootPairing.Base.coe_highestShortRoot_componentBase`: for a root system they are the highest root
  and the highest short root of the component pairing.
* `RootPairing.Base.componentHighestRoot_eq_highestRoot`,
  `RootPairing.Base.componentHighestShortRoot_eq_highestShortRoot`: for an irreducible root pairing
  these are the highest root and the highest short root.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1, nos. 2 and 8.
-/

public section

open Set TauCeti

namespace RootPairing.Base

section Definitions

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [CharZero R] [Finite ι] (b : P.Base) (C : P.Component)

/-- The **highest root of an irreducible component** `C`: a root of `C` of maximal height relative
to the base `b`. For a reduced crystallographic root pairing over a field it is the unique root of
`C` lying above every root of `C` (`RootPairing.Base.eq_componentHighestRoot_iff`). -/
noncomputable def componentHighestRoot : ι :=
  (Finite.exists_max fun i : C.supp ↦ b.height i).choose

/-- The **highest short root of an irreducible component** `C`: a root of `C` whose coroot has
maximal height relative to the base `b.flip`. For a reduced crystallographic root pairing over a
field it is the unique root of `C` whose coroot lies above every coroot of `C`. -/
noncomputable def componentHighestShortRoot : ι :=
  (Finite.exists_max fun i : C.supp ↦ b.flip.height i).choose

/-- The highest root of `C` is a root of `C`. -/
@[simp]
theorem componentOf_componentHighestRoot : P.componentOf (b.componentHighestRoot C) = C :=
  (Finite.exists_max fun i : C.supp ↦ b.height i).choose.property

/-- The highest short root of `C` is a root of `C`. -/
@[simp]
theorem componentOf_componentHighestShortRoot :
    P.componentOf (b.componentHighestShortRoot C) = C :=
  (Finite.exists_max fun i : C.supp ↦ b.flip.height i).choose.property

variable {C}

/-- No root of `C` is higher than the highest root of `C`. -/
theorem height_le_height_componentHighestRoot {j : ι} (hj : P.componentOf j = C) :
    b.height j ≤ b.height (b.componentHighestRoot C) :=
  (Finite.exists_max fun i : C.supp ↦ b.height i).choose_spec ⟨j, hj⟩

/-- No coroot of `C` is higher than the coroot of the highest short root of `C`. -/
theorem height_flip_le_height_flip_componentHighestShortRoot {j : ι} (hj : P.componentOf j = C) :
    b.flip.height j ≤ b.flip.height (b.componentHighestShortRoot C) :=
  (Finite.exists_max fun i : C.supp ↦ b.flip.height i).choose_spec ⟨j, hj⟩

variable (C)

/-- The highest root of a component is positive. -/
theorem isPos_componentHighestRoot : b.IsPos (b.componentHighestRoot C) := by
  let := P.indexNeg
  have h := b.height_le_height_componentHighestRoot (C := C) (j := -b.componentHighestRoot C)
    (by rw [indexNeg_neg, componentOf_reflectionPerm, componentOf_componentHighestRoot])
  rw [height_reflectionPerm_self] at h
  exact b.isPos_iff'.mpr (by omega)

/-- The highest short root of a component is positive. -/
theorem isPos_componentHighestShortRoot [IsDomain R] [P.IsCrystallographic] [P.IsReduced] :
    b.IsPos (b.componentHighestShortRoot C) := by
  have := P.flip_isReduced
  let := P.flip.indexNeg
  have h := b.height_flip_le_height_flip_componentHighestShortRoot (C := C)
    (j := -b.componentHighestShortRoot C)
    (by rw [indexNeg_neg, flip_reflectionPerm, componentOf_reflectionPerm,
      componentOf_componentHighestShortRoot])
  rw [height_reflectionPerm_self] at h
  exact (b.isPos_flip_iff P _).mp (b.flip.isPos_iff'.mpr (by omega))

end Definitions

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

/-- For a root system, a root of maximal height in its component lies above every root of that
component: this is the irreducible case for the component pairing. -/
private theorem root_sub_root_mem_posRootCone_of_isRootSystem [P.IsRootSystem] {i j : ι}
    (hi : ∀ k, P.componentOf k = P.componentOf i → b.height k ≤ b.height i)
    (hj : P.componentOf j = P.componentOf i) : P.root i - P.root j ∈ posRootCone P b := by
  let B := b.componentBase (P.componentOf i)
  have hθ : (⟨i, rfl⟩ : (P.componentOf i).supp) = B.highestRoot := by
    by_contra h
    have hlt := B.height_lt_height_highestRoot h
    rw [height_componentBase, height_componentBase] at hlt
    exact (hi _ B.highestRoot.property).not_gt hlt
  have h := B.root_highestRoot_sub_mem_posRootCone ⟨j, hj⟩
  rw [← hθ] at h
  obtain ⟨f, hf⟩ := (mem_posRootCone _ B).mp h
  have hf' := congrArg Subtype.val hf
  simp only [Submodule.coe_sub, Submodule.coe_sum, AddSubmonoidClass.coe_nsmul,
    coe_componentPairing_root] at hf'
  rw [hf']
  exact sum_mem fun k hk ↦ nsmul_mem (root_mem_posRootCone_of_mem_posRoots P b
    ((mem_posRoots P b _).mpr (b.isPos_of_mem_support
      ((b.mem_support_componentBase _).mp hk)))) _

/-- A root of maximal height in its component lies above every root of that component. -/
private theorem root_sub_root_mem_posRootCone_of_forall_height_le {i j : ι}
    (hi : ∀ k, P.componentOf k = P.componentOf i → b.height k ≤ b.height i)
    (hj : P.componentOf j = P.componentOf i) : P.root i - P.root j ∈ posRootCone P b := by
  -- pass to the root system on the spans of the roots and of the coroots, with the same components
  have hC (k l : ι) : (P.restrictScalars' K).componentOf k = (P.restrictScalars' K).componentOf l ↔
      P.componentOf k = P.componentOf l := by
    rw [← componentRestrictScalars'Equiv_componentOf, ← componentRestrictScalars'Equiv_componentOf,
      (P.componentRestrictScalars'Equiv K).apply_eq_iff_eq]
  have h := (b.restrictScalars' K).root_sub_root_mem_posRootCone_of_isRootSystem (i := i) (j := j)
    (fun k hk ↦ by simpa using hi k ((hC k i).mp hk)) ((hC j i).mpr hj)
  simpa using (mem_posRootCone_restrictScalars'_iff P K b _).mp h

variable {C : P.Component}

/-- **Every root of `C` lies below the highest root of `C`**: for every root `α` of `C`, `θ_C - α`
is a nonnegative integer combination of the simple roots. -/
theorem root_componentHighestRoot_sub_mem_posRootCone {j : ι} (hj : P.componentOf j = C) :
    P.root (b.componentHighestRoot C) - P.root j ∈ posRootCone P b :=
  b.root_sub_root_mem_posRootCone_of_forall_height_le
    (fun _ hk ↦ b.height_le_height_componentHighestRoot (by simpa using hk)) (by simpa using hj)

/-- **Every coroot of `C` lies below the coroot of the highest short root of `C`.** -/
theorem coroot_componentHighestShortRoot_sub_mem_posRootCone {j : ι} (hj : P.componentOf j = C) :
    P.coroot (b.componentHighestShortRoot C) - P.coroot j ∈ posRootCone P.flip b.flip := by
  have := P.flip_isReduced
  have hC (k l : ι) : P.flip.componentOf k = P.flip.componentOf l ↔
      P.componentOf k = P.componentOf l := by
    simp only [SimpleGraph.ConnectedComponent.eq, nonorthogonalGraph_flip]
  exact b.flip.root_sub_root_mem_posRootCone_of_forall_height_le
    (fun k hk ↦ b.height_flip_le_height_flip_componentHighestShortRoot
      (by simpa using (hC _ _).mp hk)) ((hC _ _).mpr (by simpa using hj))

/-- **The highest root of `C` is the only root of `C` lying above every root of `C`.** -/
theorem eq_componentHighestRoot_iff {i : ι} (hi : P.componentOf i = C) :
    i = b.componentHighestRoot C ↔
      ∀ j, P.componentOf j = C → P.root i - P.root j ∈ posRootCone P b := by
  refine ⟨fun h _ hj ↦ h ▸ b.root_componentHighestRoot_sub_mem_posRootCone hj, fun h ↦
    P.root.injective (sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b
      (h _ (b.componentOf_componentHighestRoot C))
      (b.root_componentHighestRoot_sub_mem_posRootCone hi) ?_))⟩
  abel

/-- **The highest short root of `C` is the only root of `C` whose coroot lies above every coroot
of `C`.** -/
theorem eq_componentHighestShortRoot_iff {i : ι} (hi : P.componentOf i = C) :
    i = b.componentHighestShortRoot C ↔
      ∀ j, P.componentOf j = C → P.coroot i - P.coroot j ∈ posRootCone P.flip b.flip := by
  refine ⟨fun h _ hj ↦ h ▸ b.coroot_componentHighestShortRoot_sub_mem_posRootCone hj, fun h ↦
    P.coroot.injective (sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P.flip b.flip
      (h _ (b.componentOf_componentHighestShortRoot C))
      (b.coroot_componentHighestShortRoot_sub_mem_posRootCone hi) ?_))⟩
  abel

section Order

variable {b}

/-- **The highest root of `C` takes the largest value of all roots of `C`** at a point where every
simple root is nonnegative. -/
theorem root'_le_root'_componentHighestRoot [Preorder K] [IsOrderedAddMonoid K] {x : N}
    (hx : ∀ i ∈ b.support, 0 ≤ P.root' i x) {j : ι} (hj : P.componentOf j = C) :
    P.root' j x ≤ P.root' (b.componentHighestRoot C) x := by
  have h := toLinearMap_apply_nonneg_of_mem_posRootCone hx
    (b.root_componentHighestRoot_sub_mem_posRootCone hj)
  rwa [map_sub, LinearMap.sub_apply, sub_nonneg] at h

/-- **The coroot of the highest short root of `C` takes the largest value of all coroots of `C`** at
a weight where every simple coroot is nonnegative. -/
theorem coroot'_le_coroot'_componentHighestShortRoot [Preorder K] [IsOrderedAddMonoid K] {y : M}
    (hy : ∀ i ∈ b.support, 0 ≤ P.coroot' i y) {j : ι} (hj : P.componentOf j = C) :
    P.coroot' j y ≤ P.coroot' (b.componentHighestShortRoot C) y := by
  have h := toLinearMap_apply_nonneg_of_mem_posRootCone (P := P.flip) (b := b.flip) (x := y)
    (fun i hi ↦ by rw [flip_root']; exact hy i (by rwa [flip_support] at hi))
    (b.coroot_componentHighestShortRoot_sub_mem_posRootCone hj)
  rwa [map_sub, LinearMap.sub_apply, sub_nonneg] at h

/-- **The symmetrized highest-root bound on a component**: for a symmetrizer `d` and a weight `y`
where every simple coroot is nonnegative, `d_β ⟨y, β^∨⟩ ≤ d_θ ⟨y, θ^∨⟩` for every root `β` of `C`,
where `θ` is the highest root of `C`. -/
theorem mul_coroot'_le_mul_coroot'_componentHighestRoot [PartialOrder K] [IsOrderedRing K]
    {d : ι → ℕ} (hd : P.IsSymmetrizer d) {y : M} (hy : ∀ i ∈ b.support, 0 ≤ P.coroot' i y) {j : ι}
    (hj : P.componentOf j = C) :
    (d j : K) * P.coroot' j y ≤
      d (b.componentHighestRoot C) * P.coroot' (b.componentHighestRoot C) y := by
  obtain ⟨ψ, hψ⟩ := hd.exists_linearMap b
  -- `⟨y, ψ ·⟩` takes the value `d_β ⟨y, β^∨⟩` at `β` and is nonnegative on the simple roots
  have hg (i : ι) : P.toLinearMap y (ψ (P.root i)) = d i * P.coroot' i y := by
    simp [hψ, coroot']
  obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp (b.root_componentHighestRoot_sub_mem_posRootCone hj)
  have h : 0 ≤ P.toLinearMap y (ψ (P.root (b.componentHighestRoot C) - P.root j)) := by
    rw [hf, map_sum, map_sum]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [map_nsmul, map_nsmul, hg]
    exact nsmul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy i hi)) _
  rwa [map_sub, map_sub, hg, hg, sub_nonneg] at h

end Order

section ComponentBase

variable [P.IsRootSystem] (C)

/-- **For a root system the highest root of `C` is the highest root of the component pairing of
`C`**, for the base formed by the simple roots in `C`. -/
@[simp]
theorem coe_highestRoot_componentBase :
    ((b.componentBase C).highestRoot : ι) = b.componentHighestRoot C := by
  by_contra h
  have hlt := (b.componentBase C).height_lt_height_highestRoot
    (j := ⟨b.componentHighestRoot C, b.componentOf_componentHighestRoot C⟩)
    fun h' ↦ h (congrArg Subtype.val h').symm
  rw [height_componentBase, height_componentBase] at hlt
  exact (b.height_le_height_componentHighestRoot (b.componentBase C).highestRoot.property).not_gt
    hlt

/-- **For a root system the highest short root of `C` is the highest short root of the component
pairing of `C`**, for the base formed by the simple roots in `C`. -/
@[simp]
theorem coe_highestShortRoot_componentBase :
    ((b.componentBase C).highestShortRoot : ι) = b.componentHighestShortRoot C := by
  have := (P.componentPairing C).flip_isReduced
  rw [highestShortRoot_def,
    b.eq_componentHighestShortRoot_iff (b.componentBase C).flip.highestRoot.property]
  intro j hj
  obtain ⟨f, hf⟩ := (mem_posRootCone _ _).mp
    ((b.componentBase C).flip.root_highestRoot_sub_mem_posRootCone ⟨j, hj⟩)
  have hf' := congrArg Subtype.val hf
  simp only [Submodule.coe_sub, Submodule.coe_sum, AddSubmonoidClass.coe_nsmul, flip_root,
    coe_componentPairing_coroot] at hf'
  rw [hf']
  refine sum_mem fun k hk ↦ nsmul_mem ?_ _
  rw [flip_support] at hk
  have hk' : (k : ι) ∈ b.flip.support := by
    rw [flip_support]
    exact (b.mem_support_componentBase C).mp hk
  exact root_mem_posRootCone_of_mem_posRoots P.flip b.flip
    ((mem_posRoots _ _ _).mpr (b.flip.isPos_of_mem_support hk'))

end ComponentBase

section Irreducible

variable [Nonempty ι] [P.IsIrreducible] (C)

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
/-- An irreducible root pairing has only one irreducible component. -/
private theorem componentOf_eq_of_isIrreducible (j : ι) : P.componentOf j = C := by
  have h := P.isIrreducible_iff_connected_nonorthogonalGraph.mp inferInstance
  exact h.preconnected.subsingleton_connectedComponent.elim _ _

/-- **For an irreducible root pairing the highest root of the only component is the highest
root.** -/
theorem componentHighestRoot_eq_highestRoot : b.componentHighestRoot C = b.highestRoot := by
  by_contra h
  exact (b.height_le_height_componentHighestRoot (componentOf_eq_of_isIrreducible C _)).not_gt
    (b.height_lt_height_highestRoot h)

/-- **For an irreducible root pairing the highest short root of the only component is the highest
short root.** -/
theorem componentHighestShortRoot_eq_highestShortRoot :
    b.componentHighestShortRoot C = b.highestShortRoot := by
  have := P.flip_isReduced
  rw [highestShortRoot_def]
  by_contra h
  exact (b.height_flip_le_height_flip_componentHighestShortRoot
    (componentOf_eq_of_isIrreducible C _)).not_gt (b.flip.height_lt_height_highestRoot h)

end Irreducible

end RootPairing.Base
