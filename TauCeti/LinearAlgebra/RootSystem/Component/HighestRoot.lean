/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Base
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.Algebra.Group.Submonoid.Closure
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Positive
import TauCeti.LinearAlgebra.RootSystem.Component.BaseChange.Basic
import TauCeti.LinearAlgebra.RootSystem.Dominance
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
  of `C` with this property. The difference involves only the simple roots of `C`:
  `RootPairing.Base.root_componentHighestRoot_sub_mem_closure`.
* `RootPairing.Base.eq_componentHighestRoot_iff_forall_height_le`,
  `RootPairing.Base.eq_componentHighestShortRoot_iff_forall_height_le`: both are characterized by
  maximal height.
* `RootPairing.Base.componentHighestShortRoot_componentOf`: the highest short root of a component is
  the highest root of the same component of the flipped pairing.
* `RootPairing.Base.coroot_componentHighestShortRoot_sub_mem_posRootCone`: every coroot of `C` lies
  below the coroot of the highest short root of `C`.
* `RootPairing.Base.coroot'_le_coroot'_componentHighestShortRoot`: at a weight where the simple
  coroots of `C` are nonnegative, the coroot of `θ_(s,C)` takes the largest value of all coroots of
  `C`. The simple coroots outside `C` can take any value.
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

/-- The chosen maximum of a function on a set depends only on the set. -/
private theorem choose_exists_max_congr {s t : Set ι} [Nonempty s] [Nonempty t] (h : s = t)
    (f : ι → ℤ) : ((Finite.exists_max fun i : s ↦ f i).choose : ι) =
      (Finite.exists_max fun i : t ↦ f i).choose := by
  subst h
  rfl

omit [CharZero R] [Finite ι] in
/-- Two roots lie in the same component of the flipped pairing exactly when they lie in the same
component. -/
private theorem componentOf_flip_eq_iff {i j : ι} :
    P.flip.componentOf i = P.flip.componentOf j ↔ P.componentOf i = P.componentOf j := by
  simp only [SimpleGraph.ConnectedComponent.eq, nonorthogonalGraph_flip]

/-- **The highest short root of a component is the highest root of the same component of the flipped
pairing.** -/
theorem componentHighestShortRoot_componentOf (i : ι) :
    b.componentHighestShortRoot (P.componentOf i) =
      b.flip.componentHighestRoot (P.flip.componentOf i) :=
  choose_exists_max_congr (Set.ext fun _ ↦ componentOf_flip_eq_iff.symm) b.flip.height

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

/-- For a root system, a root of maximal height in its component is the highest root of the
component pairing. -/
private theorem eq_highestRoot_componentBase [P.IsRootSystem] {C : P.Component} (i : C.supp)
    (hi : ∀ k, P.componentOf k = C → b.height k ≤ b.height i) :
    i = (b.componentBase C).highestRoot := by
  by_contra h
  have hlt := (b.componentBase C).height_lt_height_highestRoot h
  rw [height_componentBase, height_componentBase] at hlt
  exact (hi _ (b.componentBase C).highestRoot.property).not_gt hlt

/-- For a root system, a root of maximal height in its component lies above every root of that
component: this is the irreducible case for the component pairing. -/
private theorem root_sub_root_mem_closure_of_isRootSystem [P.IsRootSystem] {i j : ι}
    (hi : ∀ k, P.componentOf k = P.componentOf i → b.height k ≤ b.height i)
    (hj : P.componentOf j = P.componentOf i) : P.root i - P.root j ∈
      AddSubmonoid.closure (P.root '' (b.support ∩ (P.componentOf i).supp)) := by
  have h := (b.componentBase (P.componentOf i)).root_highestRoot_sub_mem_posRootCone ⟨j, hj⟩
  rw [← b.eq_highestRoot_componentBase ⟨i, rfl⟩ hi, posRootCone_def, support_componentBase,
    Finset.coe_preimage,
    AddSubmonoid.mem_closure_image_preimage_val_iff (P.coe_componentPairing_root _)] at h
  simpa using h

/-- A root of maximal height in its component lies above every root of that component, and the
difference is a sum of simple roots of the component. -/
private theorem root_sub_root_mem_closure_of_forall_height_le {i j : ι}
    (hi : ∀ k, P.componentOf k = P.componentOf i → b.height k ≤ b.height i)
    (hj : P.componentOf j = P.componentOf i) : P.root i - P.root j ∈
      AddSubmonoid.closure (P.root '' (b.support ∩ (P.componentOf i).supp)) := by
  -- pass to the root system on the spans of the roots and of the coroots, with the same components
  have hC (k l : ι) : (P.restrictScalars' K).componentOf k = (P.restrictScalars' K).componentOf l ↔
      P.componentOf k = P.componentOf l := by
    rw [← componentRestrictScalars'Equiv_componentOf, ← componentRestrictScalars'Equiv_componentOf,
      (P.componentRestrictScalars'Equiv K).apply_eq_iff_eq]
  have h := (b.restrictScalars' K).root_sub_root_mem_closure_of_isRootSystem (i := i) (j := j)
    (fun k hk ↦ by simpa using hi k ((hC k i).mp hk)) ((hC j i).mpr hj)
  have h' := AddSubmonoid.mem_map_of_mem (Submodule.subtype _).toAddMonoidHom h
  rw [AddMonoidHom.map_mclosure, Set.image_image] at h'
  refine AddSubmonoid.closure_mono ?_ (by simpa using h')
  rintro _ ⟨k, ⟨hk, hkC⟩, rfl⟩
  exact ⟨k, ⟨by simpa using hk, (hC k i).mp hkC⟩, by simp⟩

variable {C : P.Component}

/-- **The highest root of `C` minus any root of `C` is a sum of simple roots of `C`.** -/
theorem root_componentHighestRoot_sub_mem_closure {j : ι} (hj : P.componentOf j = C) :
    P.root (b.componentHighestRoot C) - P.root j ∈
      AddSubmonoid.closure (P.root '' (b.support ∩ C.supp)) := by
  simpa using b.root_sub_root_mem_closure_of_forall_height_le (i := b.componentHighestRoot C)
    (fun _ hk ↦ b.height_le_height_componentHighestRoot (by simpa using hk)) (by simpa using hj)

/-- **The coroot of the highest short root of `C` minus any coroot of `C` is a sum of simple coroots
of `C`.** -/
theorem coroot_componentHighestShortRoot_sub_mem_closure {j : ι} (hj : P.componentOf j = C) :
    P.coroot (b.componentHighestShortRoot C) - P.coroot j ∈
      AddSubmonoid.closure (P.coroot '' (b.support ∩ C.supp)) := by
  have := P.flip_isReduced
  induction C using SimpleGraph.ConnectedComponent.ind with | _ i
  have hC : (P.flip.componentOf i).supp = (P.componentOf i).supp :=
    Set.ext fun _ ↦ componentOf_flip_eq_iff
  have h := b.flip.root_componentHighestRoot_sub_mem_closure (componentOf_flip_eq_iff.mpr hj)
  rwa [hC, flip_support, flip_root, ← componentHighestShortRoot_componentOf] at h

/-- **Every root of `C` lies below the highest root of `C`**: for every root `α` of `C`, `θ_C - α`
is a nonnegative integer combination of the simple roots. -/
theorem root_componentHighestRoot_sub_mem_posRootCone {j : ι} (hj : P.componentOf j = C) :
    P.root (b.componentHighestRoot C) - P.root j ∈ posRootCone P b :=
  posRootCone_def P b ▸ AddSubmonoid.closure_mono (Set.image_mono Set.inter_subset_left)
    (b.root_componentHighestRoot_sub_mem_closure hj)

/-- **Every coroot of `C` lies below the coroot of the highest short root of `C`.** -/
theorem coroot_componentHighestShortRoot_sub_mem_posRootCone {j : ι} (hj : P.componentOf j = C) :
    P.coroot (b.componentHighestShortRoot C) - P.coroot j ∈ posRootCone P.flip b.flip := by
  rw [posRootCone_def, flip_root, flip_support]
  exact AddSubmonoid.closure_mono (Set.image_mono Set.inter_subset_left)
    (b.coroot_componentHighestShortRoot_sub_mem_closure hj)

/-- **The highest root of `C` is the only root of `C` lying above every root of `C`.** -/
theorem eq_componentHighestRoot_iff {i : ι} (hi : P.componentOf i = C) :
    i = b.componentHighestRoot C ↔
      ∀ j, P.componentOf j = C → P.root i - P.root j ∈ posRootCone P b :=
  ⟨fun h _ hj ↦ h ▸ b.root_componentHighestRoot_sub_mem_posRootCone hj, fun h ↦
    P.root.injective (P.rootLE_antisymm b
      ((P.rootLE_iff_sub_mem_posRootCone b).mpr
        (b.root_componentHighestRoot_sub_mem_posRootCone hi))
      ((P.rootLE_iff_sub_mem_posRootCone b).mpr (h _ (b.componentOf_componentHighestRoot C))))⟩

/-- **The highest short root of `C` is the only root of `C` whose coroot lies above every coroot
of `C`.** -/
theorem eq_componentHighestShortRoot_iff {i : ι} (hi : P.componentOf i = C) :
    i = b.componentHighestShortRoot C ↔
      ∀ j, P.componentOf j = C → P.coroot i - P.coroot j ∈ posRootCone P.flip b.flip :=
  ⟨fun h _ hj ↦ h ▸ b.coroot_componentHighestShortRoot_sub_mem_posRootCone hj, fun h ↦
    P.coroot.injective (P.flip.rootLE_antisymm b.flip
      ((P.flip.rootLE_iff_sub_mem_posRootCone b.flip).mpr
        (b.coroot_componentHighestShortRoot_sub_mem_posRootCone hi))
      ((P.flip.rootLE_iff_sub_mem_posRootCone b.flip).mpr
        (h _ (b.componentOf_componentHighestShortRoot C))))⟩

/-- **The highest root of `C` is the only root of `C` of maximal height.** -/
theorem eq_componentHighestRoot_iff_forall_height_le {i : ι} (hi : P.componentOf i = C) :
    i = b.componentHighestRoot C ↔ ∀ j, P.componentOf j = C → b.height j ≤ b.height i := by
  refine ⟨fun h _ hj ↦ h ▸ b.height_le_height_componentHighestRoot hj, fun h ↦
    (b.eq_componentHighestRoot_iff hi).mpr fun j hj ↦ ?_⟩
  subst hi
  exact posRootCone_def P b ▸ AddSubmonoid.closure_mono (Set.image_mono Set.inter_subset_left)
    (b.root_sub_root_mem_closure_of_forall_height_le h hj)

/-- **The highest short root of `C` is the only root of `C` whose coroot has maximal height.** -/
theorem eq_componentHighestShortRoot_iff_forall_height_le {i : ι} (hi : P.componentOf i = C) :
    i = b.componentHighestShortRoot C ↔
      ∀ j, P.componentOf j = C → b.flip.height j ≤ b.flip.height i := by
  have := P.flip_isReduced
  subst hi
  rw [componentHighestShortRoot_componentOf,
    b.flip.eq_componentHighestRoot_iff_forall_height_le rfl]
  simp only [componentOf_flip_eq_iff]

section Order

variable {b}

/-- An additive map which is nonnegative on `s` is monotone along the sums of elements of `s`. -/
private theorem le_of_sub_mem_closure {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Preorder B]
    [IsOrderedAddMonoid B] {s : Set A} {g : A →+ B} (hg : ∀ a ∈ s, 0 ≤ g a) {x y : A}
    (h : y - x ∈ AddSubmonoid.closure s) : g x ≤ g y := by
  have h0 : 0 ≤ g (y - x) := by
    generalize y - x = z at h ⊢
    induction h using AddSubmonoid.closure_induction with
    | mem a ha => exact hg a ha
    | zero => exact (map_zero g).ge
    | add a c _ _ ha hc => exact map_add g a c ▸ add_nonneg ha hc
  rwa [map_sub, sub_nonneg] at h0

/-- **The highest root of `C` takes the largest value of all roots of `C`** at a point where every
simple root of `C` is nonnegative. -/
theorem root'_le_root'_componentHighestRoot [Preorder K] [IsOrderedAddMonoid K] {x : N}
    (hx : ∀ i ∈ b.support, P.componentOf i = C → 0 ≤ P.root' i x) {j : ι}
    (hj : P.componentOf j = C) : P.root' j x ≤ P.root' (b.componentHighestRoot C) x :=
  le_of_sub_mem_closure (g := (P.toLinearMap.flip x).toAddMonoidHom)
    (by rintro _ ⟨i, ⟨hi, hiC⟩, rfl⟩; exact hx i hi hiC)
    (b.root_componentHighestRoot_sub_mem_closure hj)

/-- **The coroot of the highest short root of `C` takes the largest value of all coroots of `C`** at
a weight where every simple coroot of `C` is nonnegative. -/
theorem coroot'_le_coroot'_componentHighestShortRoot [Preorder K] [IsOrderedAddMonoid K] {y : M}
    (hy : ∀ i ∈ b.support, P.componentOf i = C → 0 ≤ P.coroot' i y) {j : ι}
    (hj : P.componentOf j = C) :
    P.coroot' j y ≤ P.coroot' (b.componentHighestShortRoot C) y :=
  le_of_sub_mem_closure (g := (P.toLinearMap y).toAddMonoidHom)
    (by rintro _ ⟨i, ⟨hi, hiC⟩, rfl⟩; exact hy i hi hiC)
    (b.coroot_componentHighestShortRoot_sub_mem_closure hj)

/-- **The symmetrized highest-root bound on a component**: for a symmetrizer `d` and a weight `y`
where every simple coroot of `C` is nonnegative, `d_β ⟨y, β^∨⟩ ≤ d_θ ⟨y, θ^∨⟩` for every root `β` of
`C`, where `θ` is the highest root of `C`. -/
theorem mul_coroot'_le_mul_coroot'_componentHighestRoot [Preorder K] [IsOrderedAddMonoid K]
    {d : ι → ℕ} (hd : P.IsSymmetrizer d) {y : M}
    (hy : ∀ i ∈ b.support, P.componentOf i = C → 0 ≤ P.coroot' i y) {j : ι}
    (hj : P.componentOf j = C) :
    (d j : K) * P.coroot' j y ≤
      d (b.componentHighestRoot C) * P.coroot' (b.componentHighestRoot C) y := by
  obtain ⟨ψ, hψ⟩ := hd.exists_linearMap b
  -- `g = ⟨y, ψ ·⟩` takes the value `d_β ⟨y, β^∨⟩` at `β`
  let g : M →+ K := ((P.toLinearMap y).comp ψ).toAddMonoidHom
  have hg (i : ι) : g (P.root i) = d i * P.coroot' i y := by simp [g, hψ, coroot']
  rw [← hg, ← hg]
  refine le_of_sub_mem_closure ?_ (b.root_componentHighestRoot_sub_mem_closure hj)
  rintro _ ⟨i, ⟨hi, hiC⟩, rfl⟩
  rw [hg, ← nsmul_eq_mul]
  exact nsmul_nonneg (hy i hi hiC) _

end Order

section ComponentBase

variable [P.IsRootSystem] (C)

/-- **For a root system the highest root of `C` is the highest root of the component pairing of
`C`**, for the base formed by the simple roots in `C`. -/
@[simp]
theorem coe_highestRoot_componentBase :
    ((b.componentBase C).highestRoot : ι) = b.componentHighestRoot C :=
  (congrArg Subtype.val (b.eq_highestRoot_componentBase
    ⟨b.componentHighestRoot C, b.componentOf_componentHighestRoot C⟩
    fun _ hk ↦ b.height_le_height_componentHighestRoot hk)).symm

/-- **For a root system the highest short root of `C` is the highest short root of the component
pairing of `C`**, for the base formed by the simple roots in `C`. -/
@[simp]
theorem coe_highestShortRoot_componentBase :
    ((b.componentBase C).highestShortRoot : ι) = b.componentHighestShortRoot C := by
  have := (P.componentPairing C).flip_isReduced
  rw [highestShortRoot_def,
    b.eq_componentHighestShortRoot_iff (b.componentBase C).flip.highestRoot.property]
  intro j hj
  have h := (b.componentBase C).flip.root_highestRoot_sub_mem_posRootCone ⟨j, hj⟩
  rw [posRootCone_def, flip_root, flip_support] at h ⊢
  simpa using (b.mem_closure_coroot_componentBase_iff _).mp h

end ComponentBase

section Irreducible

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [Nonempty ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base) (C : P.Component)

/-- **For an irreducible root pairing the highest root of the only component is the highest
root.** -/
theorem componentHighestRoot_eq_highestRoot : b.componentHighestRoot C = b.highestRoot := by
  by_contra h
  exact (b.height_le_height_componentHighestRoot (P.componentOf_eq_of_isIrreducible C _)).not_gt
    (b.height_lt_height_highestRoot h)

/-- **For an irreducible root pairing the highest short root of the only component is the highest
short root.** -/
theorem componentHighestShortRoot_eq_highestShortRoot :
    b.componentHighestShortRoot C = b.highestShortRoot := by
  have := P.flip_isReduced
  rw [highestShortRoot_def]
  by_contra h
  exact (b.height_flip_le_height_flip_componentHighestShortRoot
    (P.componentOf_eq_of_isIrreducible C _)).not_gt (b.flip.height_lt_height_highestRoot h)

end Irreducible

end RootPairing.Base
