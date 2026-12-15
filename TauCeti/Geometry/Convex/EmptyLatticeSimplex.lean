/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Geometry.Convex.LatticeIndex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import TauCeti.Analysis.Convex.Triangle

/-!
# Empty lattice segments and triangles are unimodular

Let `L : Submodule ℤ E` be a lattice in a real vector space `E`. A finite set `s` of at most three
points whose convex hull meets `L` exactly in the points of `s` has index `1`: its edge lattice is
its direction lattice. The dimension of `E` is arbitrary, and `s` need not be affinely
independent.

## Main statements

* `Submodule.smul_sub_add_smul_sub_mem_edgeLattice_of_add_le_one`: for points `a, b, c` of `s`
  with `a ∈ L`, a lattice vector `x • (b - a) + y • (c - a)` with `x, y ≥ 0` and `x + y ≤ 1` lies
  in the edge lattice of `s` when each point of `L` in the convex hull of `s` is a point of `s`.
* `Submodule.smul_sub_add_smul_sub_mem_edgeLattice`: for points `a, b, c` of `s`, each lattice
  vector `α • (b - a) + β • (c - a)` lies in the edge lattice of `s` when the convex hull of `s`
  meets `L` exactly in `s`.
* `Submodule.edgeLattice_eq_directionLattice_of_card_le_three`: a set of at most three points
  whose convex hull meets `L` exactly in these points has equal edge and direction lattices.
* `Submodule.latticeIndex_eq_one_of_card_le_three`: a set of at most three points whose convex
  hull meets `L` exactly in these points has index `1`.

## Implementation notes

The proof writes a vector `z` of `L` parallel to `s = {a, b, c}` as `z = α • (b - a) + β • (c - a)`
and removes the integer parts of `α` and `β`. The fractional parts `α'`, `β'` give the lattice
point `a + α' • (b - a) + β' • (c - a)` of the parallelogram on `a`, `b`, `c`. If `α' + β' ≤ 1`,
this point lies in the triangle, so it is a point of `s`. Otherwise its reflection
`b + c - (a + α' • (b - a) + β' • (c - a))` lies in the triangle and is a point of `s`. In both
cases `z` lies in the edge lattice of `s`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3.
  The planar case is the statement behind Proposition 1.1.
-/

public section

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E)

/-- Let `a`, `b`, `c` be points of a finite set `s` with `a ∈ L`, such that each point of `L` in
the convex hull of `s` is a point of `s`. A vector `x • (b - a) + y • (c - a)` of `L` with
`0 ≤ x`, `0 ≤ y` and `x + y ≤ 1` lies in the edge lattice of `s`. -/
theorem smul_sub_add_smul_sub_mem_edgeLattice_of_add_le_one {s : Finset E} {a b c : E}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (haL : a ∈ L)
    (hempty : convexHull ℝ (s : Set E) ∩ L ⊆ s)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
    (hL : x • (b - a) + y • (c - a) ∈ L) :
    x • (b - a) + y • (c - a) ∈ L.edgeLattice s := by
  have hsub : ({a, b, c} : Set E) ⊆ s := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Finset.mem_coe]
    exact ⟨ha, hb, hc⟩
  have hpL : a + x • (b - a) + y • (c - a) ∈ L := by
    rw [add_assoc]
    exact L.add_mem haL hL
  have hp : a + x • (b - a) + y • (c - a) ∈ s :=
    hempty ⟨convexHull_mono hsub (add_smul_sub_add_smul_sub_mem_convexHull hx hy hxy), hpL⟩
  have h := L.sub_mem_edgeLattice s hp ha (L.sub_mem hpL haL)
  rwa [add_assoc, add_sub_cancel_left] at h

/-- Let `a`, `b`, `c` be points of a finite set `s` whose convex hull meets `L` exactly in `s`.
Each vector `α • (b - a) + β • (c - a)` of `L` lies in the edge lattice of `s`. -/
theorem smul_sub_add_smul_sub_mem_edgeLattice {s : Finset E} {a b c : E} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hempty : convexHull ℝ (s : Set E) ∩ L = s) {α β : ℝ}
    (hz : α • (b - a) + β • (c - a) ∈ L) :
    α • (b - a) + β • (c - a) ∈ L.edgeLattice s := by
  have hsL : ∀ p ∈ s, p ∈ L := fun p hp ↦ (hempty.ge hp).2
  have hbL := L.sub_mem (hsL b hb) (hsL a ha)
  have hcL := L.sub_mem (hsL c hc) (hsL a ha)
  -- Split off the integer parts of the coefficients.
  have hsplit : α • (b - a) + β • (c - a) = (⌊α⌋ • (b - a) + ⌊β⌋ • (c - a)) +
      (Int.fract α • (b - a) + Int.fract β • (c - a)) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, ← Int.self_sub_floor,
      ← Int.self_sub_floor]
    module
  have hfractL : Int.fract α • (b - a) + Int.fract β • (c - a) ∈ L := by
    have h := L.sub_mem hz (L.add_mem (zsmul_mem hbL ⌊α⌋) (zsmul_mem hcL ⌊β⌋))
    rwa [hsplit, add_sub_cancel_left] at h
  rw [hsplit]
  refine add_mem (add_mem (zsmul_mem (L.sub_mem_edgeLattice s hb ha hbL) _)
    (zsmul_mem (L.sub_mem_edgeLattice s hc ha hcL) _)) ?_
  by_cases hle : Int.fract α + Int.fract β ≤ 1
  · exact L.smul_sub_add_smul_sub_mem_edgeLattice_of_add_le_one ha hb hc (hsL a ha) hempty.le
      (Int.fract_nonneg α) (Int.fract_nonneg β) hle hfractL
  -- Otherwise use the coefficients `1 - Int.fract α` and `1 - Int.fract β`.
  have hrefl : Int.fract α • (b - a) + Int.fract β • (c - a) =
      ((b - a) + (c - a)) - ((1 - Int.fract α) • (b - a) + (1 - Int.fract β) • (c - a)) := by
    module
  have hreflL : (1 - Int.fract α) • (b - a) + (1 - Int.fract β) • (c - a) ∈ L := by
    have h := L.sub_mem (L.add_mem hbL hcL) hfractL
    rwa [hrefl, sub_sub_cancel] at h
  rw [hrefl]
  exact sub_mem (add_mem (L.sub_mem_edgeLattice s hb ha hbL) (L.sub_mem_edgeLattice s hc ha hcL))
    (L.smul_sub_add_smul_sub_mem_edgeLattice_of_add_le_one ha hb hc (hsL a ha) hempty.le
      (by linarith [Int.fract_lt_one α]) (by linarith [Int.fract_lt_one β]) (by linarith) hreflL)

/-- A finite set `s` of at most three points whose convex hull meets `L` exactly in `s` has equal
edge lattice and direction lattice. -/
theorem edgeLattice_eq_directionLattice_of_card_le_three {s : Finset E} (hcard : s.card ≤ 3)
    (hempty : convexHull ℝ (s : Set E) ∩ L = s) :
    L.edgeLattice s = L.directionLattice s := by
  refine le_antisymm (L.edgeLattice_le_directionLattice s) ?_
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact (L.directionLattice_eq_bot_of_subsingleton ∅ (by simp)).trans_le bot_le
  obtain ⟨a, b, c, hs⟩ : ∃ a b c : E, (s : Set E) = {a, b, c} := by
    classical
    obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by have := hne.card_pos; omega
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨a, a, a, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨a, b, b, by simp⟩
    · obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 h
      exact ⟨a, b, c, by simp⟩
  obtain ⟨ha, hb, hc⟩ : a ∈ s ∧ b ∈ s ∧ c ∈ s := by simp [← Finset.mem_coe, hs]
  intro z hz
  obtain ⟨hzL, hzV⟩ := (L.mem_directionLattice s).1 hz
  rw [hs, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a _)] at hzV
  simp only [Set.image_insert_eq, Set.image_singleton, vsub_eq_sub, sub_self,
    span_insert_zero] at hzV
  obtain ⟨α, β, rfl⟩ := mem_span_pair.1 hzV
  exact L.smul_sub_add_smul_sub_mem_edgeLattice ha hb hc hempty hzL

/-- A set `s` of at most three points whose convex hull meets `L` exactly in `s` has index `1`.
The dimension of `E` is arbitrary, and `s` need not be affinely independent. -/
theorem latticeIndex_eq_one_of_card_le_three {s : Finset E} (hcard : s.card ≤ 3)
    (hempty : convexHull ℝ (s : Set E) ∩ L = s) :
    L.latticeIndex s = 1 := by
  rw [latticeIndex_def, L.edgeLattice_eq_directionLattice_of_card_le_three hcard hempty,
    AddSubgroup.relIndex_self]

/-- The segment from `0` to `1` in `ℝ` meets the lattice `ℤ` only in its endpoints, so it has
index `1`. -/
example : (AddSubgroup.toIntSubmodule (Int.castAddHom ℝ).range).latticeIndex {0, 1} = 1 := by
  refine latticeIndex_eq_one_of_card_le_three _ (Finset.card_le_two.trans (by omega)) ?_
  ext z
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc zero_le_one,
    Set.mem_inter_iff, Set.mem_Icc, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe,
    AddMonoidHom.mem_range, Int.coe_castAddHom, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, n, rfl⟩
    have h0' : 0 ≤ n := by exact_mod_cast h0
    have h1' : n ≤ 1 := by exact_mod_cast h1
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact Or.inl Int.cast_zero
    · exact Or.inr Int.cast_one
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, 0, Int.cast_zero⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, 1, Int.cast_one⟩

end Submodule
