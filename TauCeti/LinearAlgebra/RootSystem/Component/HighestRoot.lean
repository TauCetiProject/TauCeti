/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.Base
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.Algebra.Order.Monoid.Submonoid
import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# The highest root of an irreducible component

Let `b` be a base of a finite, reduced, crystallographic root pairing `P` over a domain of
characteristic zero. Neither irreducibility nor that the roots span is assumed, so `P` can be the
root datum of a reductive group. Each irreducible component `C` of `P` (`RootPairing.Component`) has
a **highest root** `θ_C`, the root of `C` lying above every root of `C`, and a **highest short
root** `θ_(s,C)`, the root of `C` whose coroot lies above every coroot of `C`. This file defines
both as indices of roots of `P`, so that no component pairing is needed to state results about them,
and proves the bounds they satisfy.

The definitions pick a root of `C` of maximal height and a root of `C` whose coroot has maximal
height, as `RootPairing.Base.highestRoot` does for the whole pairing. The bounds are those for a
root of maximal height in its component
(`RootPairing.Base.root_sub_root_mem_closure_of_forall_height_le`).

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
to the base `b`. For a reduced crystallographic root pairing over a domain it is the unique root
of `C` lying above every root of `C` (`RootPairing.Base.eq_componentHighestRoot_iff`). -/
noncomputable def componentHighestRoot : ι :=
  (Finite.exists_max fun i : C.supp ↦ b.height i).choose

/-- The **highest short root of an irreducible component** `C`: a root of `C` whose coroot has
maximal height relative to the base `b.flip`. For a reduced crystallographic root pairing over a
domain it is the unique root of `C` whose coroot lies above every coroot of `C`. -/
noncomputable def componentHighestShortRoot : ι :=
  (Finite.exists_max fun i : C.supp ↦ b.flip.height i).choose

/-- The chosen maximum of a function on a set depends only on the set. -/
private theorem choose_exists_max_congr {s t : Set ι} [Nonempty s] [Nonempty t] (h : s = t)
    (f : ι → ℤ) : ((Finite.exists_max fun i : s ↦ f i).choose : ι) =
      (Finite.exists_max fun i : t ↦ f i).choose := by
  subst h
  rfl

/-- **The highest short root of a component is the highest root of the same component of the flipped
pairing.** -/
theorem componentHighestShortRoot_componentOf (i : ι) :
    b.componentHighestShortRoot (P.componentOf i) =
      b.flip.componentHighestRoot (P.flip.componentOf i) :=
  choose_exists_max_congr (supp_componentOf_flip i).symm b.flip.height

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
theorem isPos_componentHighestRoot : b.IsPos (b.componentHighestRoot C) :=
  b.isPos_of_height_reflectionPerm_self_le (b.height_le_height_componentHighestRoot (by simp))

/-- The highest short root of a component is positive. -/
theorem isPos_componentHighestShortRoot [IsDomain R] [P.IsCrystallographic] [P.IsReduced] :
    b.IsPos (b.componentHighestShortRoot C) := by
  have := P.flip_isReduced
  induction C using SimpleGraph.ConnectedComponent.ind with | _ i
  rw [componentHighestShortRoot_componentOf]
  exact (b.isPos_flip_iff P _).mp (b.flip.isPos_componentHighestRoot _)

end Definitions

section Bounds

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [Finite ι] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base) {C : P.Component}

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
  have h := b.flip.root_componentHighestRoot_sub_mem_closure (componentOf_flip_eq_iff.mpr hj)
  rwa [supp_componentOf_flip, flip_support, flip_root, ← componentHighestShortRoot_componentOf] at h

/-- **Every root of `C` lies below the highest root of `C`**: for every root `α` of `C`, `θ_C - α`
is a nonnegative integer combination of the simple roots. -/
theorem root_componentHighestRoot_sub_mem_posRootCone {j : ι} (hj : P.componentOf j = C) :
    P.root (b.componentHighestRoot C) - P.root j ∈ posRootCone P b :=
  posRootCone_def P b ▸ AddSubmonoid.closure_mono (Set.image_mono Set.inter_subset_left)
    (b.root_componentHighestRoot_sub_mem_closure hj)

/-- **Every coroot of `C` lies below the coroot of the highest short root of `C`.** -/
theorem coroot_componentHighestShortRoot_sub_mem_posRootCone {j : ι} (hj : P.componentOf j = C) :
    P.coroot (b.componentHighestShortRoot C) - P.coroot j ∈ posRootCone P.flip b.flip := by
  have := P.flip_isReduced
  induction C using SimpleGraph.ConnectedComponent.ind with | _ i
  rw [componentHighestShortRoot_componentOf]
  exact b.flip.root_componentHighestRoot_sub_mem_posRootCone (componentOf_flip_eq_iff.mpr hj)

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
      ∀ j, P.componentOf j = C → P.coroot i - P.coroot j ∈ posRootCone P.flip b.flip := by
  have := P.flip_isReduced
  subst hi
  rw [componentHighestShortRoot_componentOf, b.flip.eq_componentHighestRoot_iff rfl]
  simp only [componentOf_flip_eq_iff, flip_root]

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

omit [P.IsReduced] in
/-- For a symmetrizer `d`, a relation `α - β = ∑ nₖ αₖ` between roots gives the relation
`d_α α^∨ - d_β β^∨ = ∑ nₖ dₖ αₖ^∨` between coroots. -/
private theorem nsmul_coroot_sub_mem_closure {d : ι → ℕ} (hd : P.IsSymmetrizer d) {s : Set ι}
    {i j : ι} (h : P.root i - P.root j ∈ AddSubmonoid.closure (P.root '' s)) :
    d i • P.coroot i - d j • P.coroot j ∈
      AddSubmonoid.closure ((fun k ↦ d k • P.coroot k) '' s) := by
  have hsymm (k l : ι) : P.root' l (d k • P.coroot k) = d l * P.coroot' l (P.root k) := by
    have h := congrArg (algebraMap ℤ R) (hd.mul_pairingIn k l)
    simp only [map_mul, map_natCast, algebraMap_pairingIn] at h
    simpa using h
  have hspan (k : ι) : d k • P.coroot k ∈ P.flip.rootSpan ℤ :=
    nsmul_mem (Submodule.subset_span (mem_range_self k)) _
  -- a sum of roots and the corresponding sum of scaled coroots have proportional pairings
  obtain ⟨y, hy, hyspan, hyx⟩ : ∃ y ∈ AddSubmonoid.closure ((fun k ↦ d k • P.coroot k) '' s),
      y ∈ P.flip.rootSpan ℤ ∧ ∀ l, P.root' l y = d l * P.coroot' l (P.root i - P.root j) := by
    generalize P.root i - P.root j = x at h ⊢
    induction h using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact ⟨_, AddSubmonoid.subset_closure ⟨k, hk, rfl⟩, hspan k, hsymm k⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, by simp⟩
    | add x x' _ _ hx hx' =>
      obtain ⟨y, hy, hys, hyx⟩ := hx
      obtain ⟨y', hy', hys', hyx'⟩ := hx'
      exact ⟨y + y', add_mem hy hy', add_mem hys hys', fun l ↦ by
        rw [map_add, hyx, hyx', map_add, mul_add]⟩
  -- so they agree, an element of the coroot lattice being determined by its pairings with the roots
  rwa [sub_eq_zero.mp (P.flip.eq_zero_of_mem_rootSpan_of_forall_coroot'_eq_zero
    (sub_mem (sub_mem (hspan i) (hspan j)) hyspan) fun l ↦ ?_)]
  change P.root' l _ = 0
  rw [map_sub, map_sub, hsymm, hsymm, hyx, map_sub, mul_sub, sub_self]

variable {b}

/-- **The highest root of `C` takes the largest value of all roots of `C`** at a point where every
simple root of `C` is nonnegative. -/
theorem root'_le_root'_componentHighestRoot [Preorder R] [IsOrderedAddMonoid R] {x : N}
    (hx : ∀ i ∈ b.support, P.componentOf i = C → 0 ≤ P.root' i x) {j : ι}
    (hj : P.componentOf j = C) : P.root' j x ≤ P.root' (b.componentHighestRoot C) x :=
  AddSubmonoid.map_le_map_of_sub_mem_closure (g := (P.toLinearMap.flip x).toAddMonoidHom)
    (by rintro _ ⟨i, ⟨hi, hiC⟩, rfl⟩; exact hx i hi hiC)
    (b.root_componentHighestRoot_sub_mem_closure hj)

/-- **The coroot of the highest short root of `C` takes the largest value of all coroots of `C`** at
a weight where every simple coroot of `C` is nonnegative. -/
theorem coroot'_le_coroot'_componentHighestShortRoot [Preorder R] [IsOrderedAddMonoid R] {y : M}
    (hy : ∀ i ∈ b.support, P.componentOf i = C → 0 ≤ P.coroot' i y) {j : ι}
    (hj : P.componentOf j = C) :
    P.coroot' j y ≤ P.coroot' (b.componentHighestShortRoot C) y := by
  have := P.flip_isReduced
  induction C using SimpleGraph.ConnectedComponent.ind with | _ i
  rw [componentHighestShortRoot_componentOf]
  exact b.flip.root'_le_root'_componentHighestRoot
    (fun k hk hkC ↦ hy k hk (componentOf_flip_eq_iff.mp hkC)) (componentOf_flip_eq_iff.mpr hj)

/-- **The symmetrized highest-root bound on a component**: for a symmetrizer `d` and a weight `y`
where every simple coroot of `C` is nonnegative, `d_β ⟨y, β^∨⟩ ≤ d_θ ⟨y, θ^∨⟩` for every root `β` of
`C`, where `θ` is the highest root of `C`. -/
theorem mul_coroot'_le_mul_coroot'_componentHighestRoot [Preorder R] [IsOrderedAddMonoid R]
    {d : ι → ℕ} (hd : P.IsSymmetrizer d) {y : M}
    (hy : ∀ i ∈ b.support, P.componentOf i = C → 0 ≤ P.coroot' i y) {j : ι}
    (hj : P.componentOf j = C) :
    (d j : R) * P.coroot' j y ≤
      d (b.componentHighestRoot C) * P.coroot' (b.componentHighestRoot C) y := by
  have h := AddSubmonoid.map_le_map_of_sub_mem_closure (g := (P.toLinearMap y).toAddMonoidHom)
    (by
      rintro _ ⟨i, ⟨hi, hiC⟩, rfl⟩
      simpa using nsmul_nonneg (hy i hi hiC) (d i))
    (nsmul_coroot_sub_mem_closure hd (b.root_componentHighestRoot_sub_mem_closure hj))
  simpa using h

end Order

end Bounds

section ComponentBase

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N]
  [Module K N] {P : RootPairing ι K M N} [Finite ι] [P.IsCrystallographic] [P.IsReduced]
  [P.IsRootSystem] (b : P.Base) (C : P.Component)

/-- **For a root system the highest root of `C` is the highest root of the component pairing of
`C`**, for the base formed by the simple roots in `C`. -/
@[simp]
theorem coe_highestRoot_componentBase :
    ((b.componentBase C).highestRoot : ι) = b.componentHighestRoot C := by
  rw [b.eq_componentHighestRoot_iff_forall_height_le (b.componentBase C).highestRoot.property]
  intro j hj
  simpa only [height_componentBase] using
    (b.componentBase C).height_le_height_highestRoot ⟨j, hj⟩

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
  induction C using SimpleGraph.ConnectedComponent.ind with | _ i
  rw [componentHighestShortRoot_componentOf, highestShortRoot_def]
  exact b.flip.componentHighestRoot_eq_highestRoot _

end Irreducible

end RootPairing.Base
