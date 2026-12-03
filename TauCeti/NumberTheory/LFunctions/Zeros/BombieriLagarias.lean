/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Normed.Field.Inversion

/-!
# Maximal dilations in the Bombieri–Lagarias argument

For a set meeting every disc about `1` in finitely many points,
`TauCeti.setOf_le_norm_div_sub_one_subset_closedBall` gives finiteness of the superlevel
sets of `z ↦ ‖z / (z - 1)‖` above `1`. If the set contains a point strictly to the
right of the critical line other than the pole, `Set.exists_finite_maximal_norm_div_sub_one`
isolates the finitely many points of maximal modulus with a strict gap to all remaining points.

## References

* E. Bombieri and J. C. Lagarias, *Complements to Li's criterion for the Riemann hypothesis*,
  J. Number Theory 77 (1999), Theorem 1.
-/

public section

namespace Set

/-- On a set meeting each disc around `1` in finitely many points and containing a non-pole point
strictly to the right of the critical line, the maximum modulus `M` of `z / (z - 1)` is
attained at finitely many points. At all other points the modulus is bounded by a common
`r ∈ (1, M)`. -/
theorem exists_finite_maximal_norm_div_sub_one {s : Set ℂ}
    (hs : ∀ R : ℝ, (s ∩ Metric.closedBall 1 R).Finite)
    (hex : ∃ z ∈ s, z ≠ 1 ∧ 1 / 2 < z.re) :
    ∃ r M : ℝ, 1 < r ∧ r < M ∧ IsGreatest ((fun z ↦ ‖z / (z - 1)‖) '' s) M ∧
      {z ∈ s | ‖z / (z - 1)‖ = M}.Finite ∧ ∀ z ∈ s, ‖z / (z - 1)‖ ≠ M → ‖z / (z - 1)‖ ≤ r := by
  obtain ⟨z, hz, hz1, hzre⟩ := hex
  let w (u : ℂ) : ℝ := ‖u / (u - 1)‖
  have hw : 1 < w z := (Complex.one_lt_norm_div_sub_one_iff z).mpr ⟨hz1, hzre⟩
  obtain ⟨a, ha, haz⟩ := exists_between hw
  let t := w '' {u ∈ s | a ≤ w u}
  have hfinite : {u ∈ s | a ≤ w u}.Finite :=
    (hs (1 / (a - 1))).subset fun u ⟨hu, hau⟩ ↦
      ⟨hu, TauCeti.setOf_le_norm_div_sub_one_subset_closedBall ha hau⟩
  have ht : t.Finite := hfinite.image w
  have hzt : w z ∈ t := ⟨z, ⟨hz, haz.le⟩, rfl⟩
  let M := sSup t
  have hM : IsGreatest t M := Nonempty.isGreatest_csSup ⟨w z, hzt⟩ ht
  have haM : a < M := haz.trans_le (hM.2 hzt)
  let t' := insert a (t \ {M})
  have ht' : t'.Finite := ht.sdiff.insert a
  have hat' : a ∈ t' := mem_insert _ _
  let r := sSup t'
  have hr : IsGreatest t' r := Nonempty.isGreatest_csSup ⟨a, hat'⟩ ht'
  have har : a ≤ r := hr.2 hat'
  have hrM : r < M := by
    rcases mem_insert_iff.mp hr.1 with h | h
    · exact h.symm ▸ haM
    · exact (hM.2 h.1).lt_of_ne (by simpa only [mem_singleton_iff] using h.2)
  have hall (u : ℂ) (hu : u ∈ s) (h : w u ≠ M) : w u ≤ r := by
    by_cases hau : a ≤ w u
    · have hut : w u ∈ t := ⟨u, ⟨hu, hau⟩, rfl⟩
      exact hr.2 (mem_insert_of_mem _ ⟨hut, by simpa only [mem_singleton_iff] using h⟩)
    · exact (le_of_not_ge hau).trans har
  refine ⟨r, M, ha.trans_le har, hrM, ⟨?_, ?_⟩, ?_, hall⟩
  · obtain ⟨u, hu, heq⟩ := hM.1
    exact ⟨u, hu.1, heq⟩
  · rintro _ ⟨u, hu, rfl⟩
    by_cases heq : w u = M
    · exact heq.le
    · exact (hall u hu heq).trans hrM.le
  · refine hfinite.subset fun u ⟨hu, heq⟩ ↦ ⟨hu, ?_⟩
    have huM : w u = M := heq
    exact huM ▸ haM.le

end Set
