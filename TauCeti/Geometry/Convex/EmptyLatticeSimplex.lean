/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Geometry.Convex.LatticeIndex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Empty lattice segments and triangles are unimodular

Let `L : Submodule ℤ E` be a lattice in a real vector space `E`. A finite set `s` of at most three
points whose convex hull meets `L` exactly in the points of `s` has index `1`: its edge lattice is
its direction lattice. The dimension of `E` is arbitrary, and `s` need not be affinely
independent.

The proof writes a vector `z` of `L` parallel to `s = {a, b, c}` as `z = α • (b - a) + β • (c - a)`
and removes the integer parts of `α` and `β`. The fractional parts `α'`, `β'` give the lattice
point `a + α' • (b - a) + β' • (c - a)` of the parallelogram on `a`, `b`, `c`. If `α' + β' ≤ 1`,
this point lies in the triangle, so it is a point of `s`. Otherwise its reflection
`b + c - (a + α' • (b - a) + β' • (c - a))` lies in the triangle and is a point of `s`. In both
cases `z` lies in the edge lattice of `s`.

## Main statements

* `add_smul_sub_add_smul_sub_mem_convexHull`: for `x, y ≥ 0` with `x + y ≤ 1`, the point
  `a + x • (b - a) + y • (c - a)` lies in the convex hull of `{a, b, c}`.
* `Submodule.directionLattice_le_edgeLattice_of_convexHull_inter_eq`: if `s = {a, b, c}` and the
  convex hull of `s` meets `L` exactly in `s`, the direction lattice of `s` lies in its edge
  lattice.
* `Submodule.latticeIndex_eq_one_of_card_le_three`: a set of at most three points whose convex
  hull meets `L` exactly in these points has index `1`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3.
  Proposition 1.1 is the planar case.
-/

public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For `x, y ≥ 0` with `x + y ≤ 1`, the point `a + x • (b - a) + y • (c - a)` lies in the convex
hull of `{a, b, c}`. -/
theorem add_smul_sub_add_smul_sub_mem_convexHull {a b c : E} {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : x + y ≤ 1) :
    a + x • (b - a) + y • (c - a) ∈ convexHull ℝ ({a, b, c} : Set E) := by
  have h := (convex_convexHull ℝ ({a, b, c} : Set E)).sum_mem (t := Finset.univ)
    (w := ![1 - x - y, x, y]) (z := ![a, b, c])
    (fun i _ ↦ by fin_cases i <;> simp [hx, hy, sub_sub, hxy])
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring)
    (fun i _ ↦ subset_convexHull ℝ _ (by fin_cases i <;> simp))
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h
  have e : a + x • (b - a) + y • (c - a) = (1 - x - y) • a + x • b + y • c := by module
  rw [e]
  exact h

namespace Submodule

variable (L : Submodule ℤ E)

/-- Let `s = {a, b, c}` be a finite set whose convex hull meets `L` exactly in `s`. Then the
direction lattice of `s` lies in its edge lattice. -/
theorem directionLattice_le_edgeLattice_of_convexHull_inter_eq {s : Finset E} {a b c : E}
    (hs : (s : Set E) = {a, b, c}) (hempty : convexHull ℝ (s : Set E) ∩ L = s) :
    L.directionLattice s ≤ L.edgeLattice s := by
  have hsL : ∀ p ∈ s, p ∈ L := fun p hp ↦ (hempty.ge hp).2
  obtain ⟨ha, hb, hc⟩ : a ∈ s ∧ b ∈ s ∧ c ∈ s := by simp [← Finset.mem_coe, hs]
  have hedge : ∀ p ∈ s, p - a ∈ L.edgeLattice s := fun p hp ↦
    L.sub_mem_edgeLattice s hp ha (L.sub_mem (hsL p hp) (hsL a ha))
  -- A lattice vector `x • (b - a) + y • (c - a)` with `x, y ≥ 0`, `x + y ≤ 1` is an edge vector.
  have hmem : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → x • (b - a) + y • (c - a) ∈ L →
      x • (b - a) + y • (c - a) ∈ L.edgeLattice s := by
    intro x y hx hy hxy hL
    have hp : a + x • (b - a) + y • (c - a) ∈ s := by
      rw [← Finset.mem_coe, ← hempty]
      refine ⟨hs ▸ add_smul_sub_add_smul_sub_mem_convexHull hx hy hxy, ?_⟩
      rw [add_assoc]
      exact L.add_mem (hsL a ha) hL
    simpa only [add_assoc, add_sub_cancel_left] using hedge _ hp
  intro z hz
  obtain ⟨hzL, hzV⟩ := (L.mem_directionLattice s).1 hz
  rw [hs, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a _)] at hzV
  simp only [Set.image_insert_eq, Set.image_singleton, vsub_eq_sub, sub_self,
    span_insert_zero] at hzV
  obtain ⟨α, β, rfl⟩ := mem_span_pair.1 hzV
  have hbL := L.sub_mem (hsL b hb) (hsL a ha)
  have hcL := L.sub_mem (hsL c hc) (hsL a ha)
  have hsplit : α • (b - a) + β • (c - a) = (⌊α⌋ • (b - a) + ⌊β⌋ • (c - a)) +
      (Int.fract α • (b - a) + Int.fract β • (c - a)) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, ← Int.self_sub_floor,
      ← Int.self_sub_floor]
    module
  have hfloorL := L.add_mem (zsmul_mem hbL ⌊α⌋) (zsmul_mem hcL ⌊β⌋)
  have hfractL : Int.fract α • (b - a) + Int.fract β • (c - a) ∈ L := by
    have h := L.sub_mem hzL hfloorL
    rwa [hsplit, add_sub_cancel_left] at h
  rw [hsplit]
  refine add_mem (add_mem (zsmul_mem (hedge b hb) _) (zsmul_mem (hedge c hc) _)) ?_
  obtain ⟨hα, hβ⟩ := And.intro (Int.fract_lt_one α) (Int.fract_lt_one β)
  by_cases hle : Int.fract α + Int.fract β ≤ 1
  · exact hmem _ _ (Int.fract_nonneg α) (Int.fract_nonneg β) hle hfractL
  -- Otherwise the reflected point `b + c - p` lies in the triangle.
  have hrefl : Int.fract α • (b - a) + Int.fract β • (c - a) =
      ((b - a) + (c - a)) - ((1 - Int.fract α) • (b - a) + (1 - Int.fract β) • (c - a)) := by
    module
  have hreflL : (1 - Int.fract α) • (b - a) + (1 - Int.fract β) • (c - a) ∈ L := by
    have h := L.sub_mem (L.add_mem hbL hcL) hfractL
    rwa [hrefl, sub_sub_cancel] at h
  rw [hrefl]
  exact sub_mem (add_mem (hedge b hb) (hedge c hc))
    (hmem _ _ (by linarith) (by linarith) (by linarith) hreflL)

/-- A set `s` of at most three points whose convex hull meets `L` exactly in `s` has index `1`.
The dimension of `E` is arbitrary, and `s` need not be affinely independent. -/
theorem latticeIndex_eq_one_of_card_le_three {s : Finset E} (hcard : s.card ≤ 3)
    (hempty : convexHull ℝ (s : Set E) ∩ L = s) :
    L.latticeIndex s = 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact L.latticeIndex_empty
  obtain ⟨a, b, c, hs⟩ : ∃ a b c : E, (s : Set E) = {a, b, c} := by
    classical
    obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by
      have := hne.card_pos
      omega
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨a, a, a, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨a, b, b, by simp⟩
    · obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 h
      exact ⟨a, b, c, by simp⟩
  rw [latticeIndex_def, AddSubgroup.relIndex_eq_one]
  exact L.directionLattice_le_edgeLattice_of_convexHull_inter_eq hs hempty

end Submodule
