/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression

import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.Topology.CWComplex.Classical.Zero

/-!
# Attaching cells of dimension other than one creates no loops

Let `C` be a relative CW complex over a base `D` in a Hausdorff space. If `C` has no `1`-cells
and every loop in `D` is nullhomotopic, then every loop in `C` is nullhomotopic
(`TauCeti.subsingleton_fundamentalGroup_of_isEmpty_cell_one`). The `0`-cells are isolated points
of the `0`-skeleton, while cells of dimension at least `2` cannot carry new loops.

This is the form in which the cell attachment theorem of Morse theory controls the fundamental
group of a sublevel set: crossing a critical level attaches one cell along the lower sublevel for
each critical point, of dimension its index, so critical points of index one are the only ones
that can create loops.

The proof compresses loops into the `1`-skeleton. Every point of `C` is joined by a path to the
`1`-skeleton (`TauCeti.exists_joined_skeletonLT`), and a loop based in the `1`-skeleton is
homotopic, relative to its basepoint, to a loop in the `1`-skeleton
(`TauCeti.exists_path_homotopic_skeletonLT`). Without `1`-cells the `1`-skeleton equals the
`0`-skeleton `skeletonLT C 1`, the union of `D` with the `0`-cells. Every subset of the
`0`-skeleton meeting `D` in a closed set is closed
(`TauCeti.isClosed_iff_isClosed_inter_base_of_subset_skeletonLT_one`), so a loop in the
`0`-skeleton cannot leave such a subset whose complement there is also closed
(`TauCeti.forall_mem_of_subset_skeletonLT_one`). So a loop in the `1`-skeleton stays in `D` when its
basepoint lies in `D`, where it is nullhomotopic, and is constant at a `0`-cell otherwise.

## Main results

* `TauCeti.subsingleton_fundamentalGroup_of_isEmpty_cell_one`: attaching cells of dimension other
  than one along a base with trivial fundamental groups gives trivial fundamental groups.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 1.2, Proposition 1.26, and Section 4.1, Corollary 4.12.
-/

public section

open Set Topology Topology.RelCWComplex unitInterval

universe u

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- **Attaching cells of dimension other than one creates no loops.** Let `C` be a relative CW
complex over `D` in a Hausdorff space, with no `1`-cells. If the fundamental group of `D` is
trivial at every basepoint, then so is the fundamental group of `C`. -/
theorem subsingleton_fundamentalGroup_of_isEmpty_cell_one (h₁ : IsEmpty (cell C 1))
    (hD : ∀ x : D, Subsingleton (FundamentalGroup D x)) (x : C) :
    Subsingleton (FundamentalGroup C x) := by
  set A : Set X := (skeletonLT C (((1 : ℕ) : ℕ∞) + 1) : Set X) with hA
  have hAC : A ⊆ C := (skeletonLT C _).subset_complex
  -- Without `1`-cells, the `1`-skeleton is the `0`-skeleton `skeletonLT C 1`.
  have hA₁ : A ⊆ skeletonLT C 1 := by
    rw [hA, ← skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := C) 1, iUnion_of_empty,
      union_empty, Nat.cast_one]
  have hDC : D ⊆ C := base_subset_complex
  -- Move the basepoint to a point `a` of the `1`-skeleton.
  obtain ⟨a, ha⟩ := exists_joined_skeletonLT (n := 1) rfl hAC x
  suffices Subsingleton (FundamentalGroup C (inclusion hAC a)) from
    (FundamentalGroup.fundamentalGroupMulEquivOfPath ha.somePath).symm.injective.subsingleton
  refine subsingleton_fundamentalGroup_iff.2 fun γ ↦ ?_
  -- Compress the loop into the `1`-skeleton.
  obtain ⟨γ', hγ'⟩ := exists_path_homotopic_skeletonLT one_pos rfl hAC γ
  have hγ'₁ (t : I) : ((γ' t : A) : X) ∈ skeletonLT C 1 := hA₁ (γ' t).property
  let γ'X : C(I, X) := ⟨fun t ↦ γ' t, by fun_prop⟩
  -- `γ'X` is the compressed loop read in `X`, pointwise the loop `γ'` pushed into `C`.
  have hγ'X (t : I) : ((γ'.map (continuous_inclusion hAC) t : C) : X) = γ'X t := rfl
  have hγ'X₀ : γ'X 0 = a := by simp [γ'X]
  -- The compressed loop stays in `D` or at a single `0`-cell, an isolated point of the 1-skeleton.
  rcases forall_mem_base_or_exists_forall_eq_zeroCellCenter γ'X hγ'₁ with hmem | ⟨i, hi⟩
  · -- Inside `C`, the base `D` is homeomorphic to `D` itself, so its loops are nullhomotopic.
    let e := (IsEmbedding.inclusion hDC).toHomeomorph
    let b : range (inclusion hDC) := ⟨inclusion hAC a, ⟨a, hγ'X₀ ▸ hmem 0⟩, rfl⟩
    have := hD (e.symm b)
    have : Subsingleton (FundamentalGroup (range (inclusion hDC)) b) :=
      e.symm.toHomotopyEquiv.subsingleton_fundamentalGroup b
    exact hγ'.symm.trans (Path.homotopic_refl_of_forall_mem_of_subsingleton (x := b) _
      fun t ↦ ⟨⟨_, hmem t⟩, Subtype.ext (hγ'X t).symm⟩)
  · have hconst : γ'.map (continuous_inclusion hAC) = Path.refl _ := by
      ext t
      exact (hγ'X t).trans ((hi t).trans ((hi 0).symm.trans hγ'X₀))
    exact hγ'.symm.trans (by rw [hconst])

end TauCeti
