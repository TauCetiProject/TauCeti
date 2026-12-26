/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.List.Sort

/-!
# Forward substitution for nonlinear triangular coordinate changes

Suppose the correction to each coordinate depends only on inputs of strictly
lower rank. A single pass in nondecreasing order inverts addition of the
correction. Equal ranks are allowed and each coordinate may itself be a block.
The substitution preserves smooth dependence on auxiliary parameters.
-/

public section

noncomputable section

namespace TauCeti

open Function
open scoped ContDiff

variable {ι β : Type*} {E : ι → Type*}

/-- A correction in row `i` can only depend on rows strictly earlier in the ranking. -/
@[expose] def IsStrictlyTriangular [LT β] (rank : ι → β) (f : (∀ i, E i) → (∀ i, E i)) : Prop :=
  ∀ i x y, (∀ j, rank j < rank i → x j = y j) → f x i = f y i

/-- Subtract successive corrections, using the entries already recovered. -/
@[expose] def forwardSubstitute [DecidableEq ι] [∀ i, AddGroup (E i)]
    (f : (∀ i, E i) → (∀ i, E i)) : List ι → (∀ i, E i) → (∀ i, E i)
  | [], y => y
  | i :: l, y => forwardSubstitute f l (update y i (y i - f y i))

namespace IsStrictlyTriangular

section Inversion

variable [DecidableEq ι] [∀ i, AddGroup (E i)] [Preorder β]
  {rank : ι → β} {f : (∀ i, E i) → (∀ i, E i)} (hf : IsStrictlyTriangular rank f)
include hf

theorem injective_forwardSubstitute (l : List ι) : Injective (forwardSubstitute f l) := by
  induction l with
  | nil => exact injective_id
  | cons i l ih =>
    intro x y h
    have he := ih h
    have hne (j : ι) (hj : j ≠ i) : x j = y j := by
      simpa only [update_of_ne hj] using congrFun he j
    have hfi := hf i x y fun j hj ↦ hne j (ne_of_apply_ne rank hj.ne)
    funext j
    by_cases hj : j = i
    · subst j
      simpa only [update_self, hfi, sub_left_inj] using congrFun he i
    exact hne j hj

private theorem recover (l : List ι) (hl : l.Nodup)
    (hs : l.Pairwise fun i j ↦ rank i ≤ rank j) (x y : ∀ i, E i)
    (hy : ∀ i, y i = if i ∈ l then x i + f x i else x i) :
    forwardSubstitute f l y = x := by
  induction l generalizing y with
  | nil =>
    exact funext fun i ↦ by simpa [forwardSubstitute] using hy i
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hle, hs⟩ := List.pairwise_cons.mp hs
    have hfi := hf i y x fun j hj ↦ by
      have hne := ne_of_apply_ne rank hj.ne
      have hnot : j ∉ l := fun h ↦ hj.not_ge (hle j h)
      simpa [hne, hnot] using hy j
    rw [forwardSubstitute]
    apply ih hl hs
    intro j
    by_cases hj : j = i
    · subst j
      simp [hi, hfi, hy i]
    simpa [hj] using hy j

/-- One substitution per coordinate suffices. No order among tied rows is prescribed. -/
theorem forwardSubstitute_add {l : List ι} (hl : l.Nodup)
    (hs : l.Pairwise fun i j ↦ rank i ≤ rank j) (hall : ∀ i, i ∈ l) (x : ∀ i, E i) :
    forwardSubstitute f l (x + f x) = x :=
  hf.recover l hl hs x _ (fun i ↦ by simp [hall])

/-- A row order for forward substitution gives a two-sided inverse. -/
def addEquivOfList {l : List ι} (hl : l.Nodup)
    (hs : l.Pairwise fun i j ↦ rank i ≤ rank j) (hall : ∀ i, i ∈ l) :
    (∀ i, E i) ≃ (∀ i, E i) where
  toFun x := x + f x
  invFun := forwardSubstitute f l
  left_inv := hf.forwardSubstitute_add hl hs hall
  right_inv _ := hf.injective_forwardSubstitute l (hf.forwardSubstitute_add hl hs hall _)

end Inversion

section Finite

variable [LinearOrder β] [Fintype ι] (rank : ι → β)

/-- A list containing every coordinate once in nondecreasing rank. -/
def order : List ι :=
  Finset.univ.toList.insertionSort fun i j ↦ rank i ≤ rank j

theorem order_nodup : (order rank).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem order_pairwise : (order rank).Pairwise fun i j ↦ rank i ≤ rank j := by
  let : Std.Total (fun i j ↦ rank i ≤ rank j) := ⟨fun _ _ ↦ le_total _ _⟩
  let : IsTrans ι (fun i j ↦ rank i ≤ rank j) := ⟨fun _ _ _ ↦ le_trans⟩
  exact List.pairwise_insertionSort _ _

@[simp] theorem mem_order (i : ι) : i ∈ order rank := by
  simp [order]

@[simp] theorem length_order : (order rank).length = Fintype.card ι := by
  simp [order]

variable {rank} [DecidableEq ι] [∀ i, AddGroup (E i)] {f : (∀ i, E i) → (∀ i, E i)}
  (hf : IsStrictlyTriangular rank f)

/-- Addition of a strictly triangular map on a finite product is an equivalence. -/
def addEquiv : (∀ i, E i) ≃ (∀ i, E i) :=
  hf.addEquivOfList (order_nodup rank) (order_pairwise rank) (mem_order rank)

@[simp] theorem addEquiv_apply (x : ∀ i, E i) :
    hf.addEquiv x = x + f x := (rfl)

theorem addEquiv_symm_apply (y : ∀ i, E i) :
    hf.addEquiv.symm y = forwardSubstitute f (order rank) y := (rfl)

end Finite

end IsStrictlyTriangular

/-- Forward substitution preserves smooth dependence on a parameter. The correction
may depend on that parameter and the intermediate vector of coordinates. -/
theorem contDiffOn_forwardSubstitute {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {s : Set X} {n : WithTop ℕ∞} {f : X → (∀ i, E i) → (∀ i, E i)}
    (hf : ∀ y : X → (∀ i, E i), ContDiffOn 𝕜 n y s →
      ContDiffOn 𝕜 n (fun x ↦ f x (y x)) s)
    (l : List ι) {y : X → (∀ i, E i)} (hy : ContDiffOn 𝕜 n y s) :
    ContDiffOn 𝕜 n (fun x ↦ forwardSubstitute (f x) l (y x)) s := by
  induction l generalizing y with
  | nil => exact hy
  | cons i l ih =>
    simp only [forwardSubstitute]
    apply ih
    rw [contDiffOn_pi]
    intro j
    by_cases h : j = i
    · subst j
      simp only [update_self]
      exact (contDiffOn_pi.mp hy i).sub (contDiffOn_pi.mp (hf y hy) i)
    simp only [update_of_ne h]
    exact contDiffOn_pi.mp hy j

end TauCeti
