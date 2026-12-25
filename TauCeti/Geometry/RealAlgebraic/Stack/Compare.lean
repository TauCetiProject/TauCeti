/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RealAlgebraic.Stack.Basic

/-!
# Comparison patterns of a stack

For a point `z = (x, s)` of the cylinder `X × α` over a stack `θ₀ < ⋯ < θₖ₋₁`, the function
`i ↦ compare s (θ i x)` records whether the height `s` lies below, on or above each section over
`x`. This comparison pattern determines the cell containing the point: on section `l` it is
`i ↦ compare l i`, and on sector `j` it is `.gt` at the sections below the sector and `.lt` at
the others. In particular the pattern of a cell does not depend on the base point.

When the values lie in a dense linear order without endpoints, every cell lies over the whole
base, so every pattern that occurs over one point of the base occurs over every point
(`TauCeti.exists_forall_compare_eq`). A set of points cut out by a condition on comparison
patterns is the union of the sections and sectors whose patterns satisfy the condition
(`TauCeti.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet`). This decomposes regions bounded
by sections of the stack, such as the points strictly between two sections, into cells.

## Main declarations

* `TauCeti.mem_sectionSet_iff_forall_compare`, `TauCeti.mem_sectorSet_iff_forall_compare`: the
  comparison patterns of the sections and the sectors.
* `TauCeti.exists_forall_compare_eq`: a comparison pattern over one point of the base occurs over
  every point.
* `TauCeti.setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet`: the set of points whose
  comparison pattern satisfies a condition is a union of sections and sectors.
-/

public section

open Set

namespace TauCeti

variable {X α : Type*} {k : ℕ} [LinearOrder α] {θ : Fin k → X → α}

/-- A point lies in sector `j` exactly when its height lies above the sections below the sector
and below all other sections. -/
theorem mem_sectorSet_iff_forall_compare {j : Fin (k + 1)} {z : X × α} :
    z ∈ sectorSet θ j ↔ ∀ i, compare z.2 (θ i z.1) = if i.castSucc < j then .gt else .lt := by
  rw [mem_sectorSet]
  refine ⟨fun hz i ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · split_ifs with hi
    · exact compare_gt_iff_gt.2 (hz.1 i hi)
    · exact compare_lt_iff_lt.2 (hz.2 i (not_lt.1 hi))
  · simpa [hi, compare_gt_iff_gt] using h i
  · simpa [not_lt.2 hi, compare_lt_iff_lt] using h i

/-- If the stack is strictly increasing over the base point of `z`, then `z` lies on section `l`
exactly when its height compares with every section as `l` compares with its index. -/
theorem mem_sectionSet_iff_forall_compare {l : Fin k} {z : X × α}
    (hθ : StrictMono fun i ↦ θ i z.1) :
    z ∈ sectionSet θ l ↔ ∀ i, compare z.2 (θ i z.1) = compare l i := by
  refine ⟨fun hz i ↦ ?_, fun h ↦ ?_⟩
  · rw [← mem_sectionSet.1 hz, ← cmp_eq_compare, ← cmp_eq_compare, hθ.cmp_map_eq]
  · exact mem_sectionSet.2 (compare_eq_iff_eq.1 ((h l).trans (compare_eq_iff_eq.2 rfl))).symm

/-- **Comparison patterns lift along the base.** If the stack is strictly increasing over `x` and
over `y`, with values in a dense linear order without endpoints, every way in which a height `s`
compares with the sections over `y` is realised by some height `t` over `x`. -/
theorem exists_forall_compare_eq [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {x y : X}
    (hx : StrictMono fun i ↦ θ i x) (hy : StrictMono fun i ↦ θ i y) (s : α) :
    ∃ t, ∀ i, compare t (θ i x) = compare s (θ i y) := by
  have : Nonempty α := ⟨s⟩
  -- Restrict the stack to the base `Bool`, with `true` over `x` and `false` over `y`.
  let θ' : Fin k → Bool → α := fun i b ↦ θ i (bif b then x else y)
  have hθ' (b : Bool) : StrictMono fun i ↦ θ' i b := by cases b <;> assumption
  obtain ⟨l, hl⟩ | ⟨j, hj⟩ : (∃ l, (false, s) ∈ sectionSet θ' l) ∨
      ∃ j, (false, s) ∈ sectorSet θ' j := by
    simpa only [mem_union, mem_iUnion] using (iUnion_sectionSet_union_iUnion_sectorSet
      fun b ↦ (hθ' b).monotone).ge (mem_univ (false, s))
  -- `θ' i true` and `θ' i false` reduce to `θ i x` and `θ i y`.
  · refine ⟨θ l x, fun i ↦ ?_⟩
    exact ((mem_sectionSet_iff_forall_compare (z := (true, θ l x)) (hθ' true)).1
      (mem_sectionSet.2 rfl) i).trans ((mem_sectionSet_iff_forall_compare hy).1 hl i).symm
  · obtain ⟨⟨b, t⟩, ht, hb⟩ := (fst_image_sectorSet hθ' j).ge (mem_univ true)
    obtain rfl : b = true := hb
    exact ⟨t, fun i ↦ (mem_sectorSet_iff_forall_compare.1 ht i).trans
      (mem_sectorSet_iff_forall_compare.1 hj i).symm⟩

/-- For a pointwise strictly increasing stack, the set of points whose comparison pattern with
the sections satisfies `Φ` is the union of the sections `l` with `Φ (compare l ·)` and the
sectors whose comparison pattern satisfies `Φ`. -/
theorem setOf_eq_biUnion_sectionSet_union_biUnion_sectorSet (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    (Φ : (Fin k → Ordering) → Prop) :
    {z : X × α | Φ fun i ↦ compare z.2 (θ i z.1)} =
      (⋃ l ∈ {l : Fin k | Φ fun i ↦ compare l i}, sectionSet θ l) ∪
        ⋃ j ∈ {j : Fin (k + 1) | Φ fun i ↦ if i.castSucc < j then .gt else .lt},
          sectorSet θ j := by
  ext z
  have hsec {l : Fin k} (hl : z ∈ sectionSet θ l) :
      (fun i ↦ compare z.2 (θ i z.1)) = fun i ↦ compare l i :=
    funext ((mem_sectionSet_iff_forall_compare (hθ z.1)).1 hl)
  have hsec' {j : Fin (k + 1)} (hj : z ∈ sectorSet θ j) :
      (fun i ↦ compare z.2 (θ i z.1)) = fun i ↦ if i.castSucc < j then .gt else .lt :=
    funext (mem_sectorSet_iff_forall_compare.1 hj)
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, exists_prop]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨l, hl⟩ | ⟨j, hj⟩ : (∃ l, z ∈ sectionSet θ l) ∨ ∃ j, z ∈ sectorSet θ j := by
      simpa only [mem_union, mem_iUnion] using
        (iUnion_sectionSet_union_iUnion_sectorSet fun x ↦ (hθ x).monotone).ge (mem_univ z)
    · exact .inl ⟨l, hsec hl ▸ h, hl⟩
    · exact .inr ⟨j, hsec' hj ▸ h, hj⟩
  · rintro (⟨l, h, hl⟩ | ⟨j, h, hj⟩)
    · exact (hsec hl).symm ▸ h
    · exact (hsec' hj).symm ▸ h

end TauCeti
